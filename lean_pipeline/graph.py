"""Readable dependency graphs (DOT / JSON / rendered SVG, PNG, PDF).

A raw dump of every repository edge is unreadable for anything but a toy repository: hundreds
of anonymous ``example``s that nobody depends on end up in one row, a few
widely used definitions pull edges across the whole picture, every use of a constructor or field
(``MyNat.succ``, ``Point.x``) is drawn as its own edge, and dozens of unrelated files are laid
out side by side. This module builds a *view* of the graph instead:

* constructors/fields are folded into their parent type (done at extraction: ``target_uid``);
* anonymous declarations (``example``, unnamed ``instance``) and isolated nodes are hidden
  unless requested;
* transitive edges are removed (``a → b → c`` hides ``a → c``) – reachability is unchanged;
* *hubs* (declarations used by many others) keep their node but their incoming edges are
  replaced by a "used by N" badge;
* nodes are grouped in one cluster per file, leaf chains are staggered over several ranks and
  disconnected components are stacked in a grid instead of one long row;
* ``--focus`` shows the neighbourhood of one declaration; ``--level file|namespace`` aggregates.
"""

from __future__ import annotations

import json
import math
import shutil
import sqlite3
import subprocess
from collections import defaultdict, deque
from dataclasses import dataclass, field

ANONYMOUS_KINDS = {"example", "instance"}

# kind -> (shape, style, fill, border); muted pastel fills, darker borders of the same hue
KIND_STYLE: dict[str, tuple[str, str, str, str]] = {
    "theorem": ("box", "rounded,filled", "#dbe8f7", "#3a6ea5"),
    "def": ("box", "filled", "#fdf1d6", "#b07d1a"),
    "type": ("box", "filled,bold", "#dcefe0", "#2f7a46"),
    "instance": ("box", "rounded,filled,dashed", "#ece4f6", "#6f52a3"),
    "example": ("box", "rounded,filled", "#eef0f2", "#8a939c"),
    "other": ("box", "filled", "#f4f4f4", "#777777"),
}
KIND_GROUP = {
    "theorem": "theorem", "lemma": "theorem",
    "def": "def", "abbrev": "def", "opaque": "def", "axiom": "def",
    "structure": "type", "class": "type", "inductive": "type", "class_inductive": "type",
    "instance": "instance", "example": "example",
}
GROUP_TITLE = {"theorem": "theorem / lemma", "def": "def / abbrev", "type": "structure / class / inductive",
               "instance": "instance", "example": "example", "other": "other"}
ROLE_STYLE = {"proof": 'color="#4a4a4a"', "statement": 'color="#8c8c8c", style=dashed',
              "both": 'color="#4a4a4a", penwidth=1.4'}


@dataclass
class Options:
    role: str = "all"                  # statement | proof | all
    level: str = "decl"                # decl | file | namespace
    focus: list[str] = field(default_factory=list)
    depth: int = 2
    direction: str = "both"            # deps | users | both
    files: list[str] = field(default_factory=list)  # substrings of file paths to keep
    exclude: list[str] = field(default_factory=list)  # substrings of file paths to drop
    examples: bool = False             # keep anonymous declarations (example / unnamed instance)
    isolated: bool = False             # keep nodes without edges
    reduce: bool = True                # transitive reduction
    hub: int = 12                      # in-degree above which incoming edges are collapsed (0 = never)
    clusters: bool = True
    stagger: int = 3                   # spread degree-1 leaves over this many ranks (1 = off)
    rankdir: str = "BT"                # BT: foundations on top, arrows point to what is used
    raw: bool = False                  # every edge, no filtering or layout help


@dataclass
class Node:
    uid: str
    name: str | None
    kind: str
    file: str
    line: int
    namespace: str
    statement: str
    partial: bool
    used_by: int = 0                   # hidden incoming edges (hub)
    focus: bool = False


@dataclass
class Graph:
    nodes: dict[str, Node]
    edges: dict[tuple[str, str], str]  # (user, used) -> proof | statement | both
    weights: dict[tuple[str, str], int] = field(default_factory=dict)  # aggregated levels only
    level: str = "decl"
    notes: list[str] = field(default_factory=list)


# --- loading -----------------------------------------------------------------------------------

def load(con: sqlite3.Connection, role: str = "all") -> Graph:
    nodes: dict[str, Node] = {}
    for uid, name, kind, file, line, ns, stmt, status in con.execute(
            "SELECT uid, name, kind, file, start_line, namespace, statement, parse_status FROM declarations"):
        nodes[uid] = Node(uid, name, kind or "?", file or "", line or 0,
                          "" if ns in (None, "[anonymous]") else ns, stmt or "", status != "ok")
    edges: dict[tuple[str, str], str] = {}
    for s, t, r in con.execute("SELECT source, target, role FROM dependency_edges"):
        if t not in nodes or (role != "all" and r != role):
            continue
        prev = edges.get((s, t))
        edges[(s, t)] = r if prev in (None, r) else "both"
    return Graph(nodes, edges)


# --- transformations ---------------------------------------------------------------------------

def _match(nodes: dict[str, Node], query: str) -> list[str]:
    exact = [u for u, n in nodes.items() if query in (u, n.name)]
    if exact:
        return exact
    return [u for u, n in nodes.items() if n.name and n.name.endswith("." + query)]


def _neighbourhood(g: Graph, seeds: list[str], depth: int, direction: str) -> set[str]:
    out_adj, in_adj = defaultdict(list), defaultdict(list)
    for s, t in g.edges:
        out_adj[s].append(t)
        in_adj[t].append(s)
    keep = set(seeds)
    for adj, enabled in ((out_adj, direction in ("deps", "both")), (in_adj, direction in ("users", "both"))):
        if not enabled:
            continue
        dist = {s: 0 for s in seeds}
        queue = deque(seeds)
        while queue:
            u = queue.popleft()
            if depth and dist[u] >= depth:
                continue
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        keep |= dist.keys()
    return keep


def _restrict(g: Graph, keep: set[str]) -> None:
    g.nodes = {u: n for u, n in g.nodes.items() if u in keep}
    g.edges = {e: r for e, r in g.edges.items() if e[0] in keep and e[1] in keep}


def _sccs(nodes: list[str], adj: dict[str, set[str]]) -> dict[str, int]:
    """Tarjan (iterative): node -> component id."""
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    comp: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    counter = n_comp = 0
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(adj.get(root, ())))]
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack.add(root)
        while work:
            v, it = work[-1]
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    work.append((w, iter(adj.get(w, ()))))
                    break
                if w in on_stack:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    while True:
                        w = stack.pop()
                        on_stack.discard(w)
                        comp[w] = n_comp
                        if w == v:
                            break
                    n_comp += 1
    return comp


def transitive_reduction(edges: set[tuple[str, str]]) -> set[tuple[str, str]]:
    """Drop ``u → w`` when ``w`` is reachable from ``u`` through another path. Edges inside a cycle
    (mutual definitions) are kept as they are."""
    adj: dict[str, set[str]] = defaultdict(set)
    for s, t in edges:
        adj[s].add(t)
    nodes = sorted({x for e in edges for x in e})
    comp = _sccs(nodes, adj)
    cadj: dict[int, set[int]] = defaultdict(set)
    for s, t in edges:
        if comp[s] != comp[t]:
            cadj[comp[s]].add(comp[t])
    reach: dict[int, set[int]] = {}

    def reachable(c: int) -> set[int]:  # memoised, iterative post-order (condensation is a DAG)
        todo = [c]
        while todo:
            x = todo[-1]
            pending = [y for y in cadj.get(x, ()) if y not in reach]
            if pending:
                todo.extend(pending)
                continue
            todo.pop()
            if x not in reach:
                r: set[int] = set()
                for y in cadj.get(x, ()):
                    r.add(y)
                    r |= reach[y]
                reach[x] = r
        return reach[c]

    redundant: set[tuple[int, int]] = set()
    for c, succ in list(cadj.items()):
        for y in succ:
            if any(y in reachable(z) for z in succ if z != y):
                redundant.add((c, y))
    return {(s, t) for s, t in edges if comp[s] == comp[t] or (comp[s], comp[t]) not in redundant}


def build(g: Graph, opt: Options) -> Graph:
    if opt.raw:
        return g
    for q in opt.focus:
        if not _match(g.nodes, q):
            raise SystemExit(f"error: no declaration matching {q!r}")
    if opt.files:
        _restrict(g, {u for u, n in g.nodes.items() if any(f in n.file for f in opt.files)})
    if opt.exclude:
        _restrict(g, {u for u, n in g.nodes.items() if not any(f in n.file for f in opt.exclude)})
    if opt.focus:
        seeds = [u for q in opt.focus for u in _match(g.nodes, q)]
        _restrict(g, _neighbourhood(g, seeds, opt.depth, opt.direction))
        for u in seeds:
            g.nodes[u].focus = True
    elif not opt.examples:
        _restrict(g, {u for u, n in g.nodes.items() if n.name})

    if opt.level != "decl":
        return aggregate(g, opt)

    if opt.hub and not opt.focus:
        indeg: dict[str, int] = defaultdict(int)
        for _, t in g.edges:
            indeg[t] += 1
        hubs = {u for u, d in indeg.items() if d > opt.hub}
        for u in hubs:
            g.nodes[u].used_by = indeg[u]
        if hubs:
            g.edges = {e: r for e, r in g.edges.items() if e[1] not in hubs}
            g.notes.append(f"{len(hubs)} declarations used by more than {opt.hub} others are drawn "
                           f"with a 'used by N' badge instead of their incoming edges (--hub)")
    if opt.reduce:
        n_before = len(g.edges)
        kept = transitive_reduction(set(g.edges))
        g.edges = {e: r for e, r in g.edges.items() if e in kept}
        if n_before > len(g.edges):
            g.notes.append(f"{n_before - len(g.edges)} transitive edges hidden (--no-reduce)")
    if not opt.isolated:
        linked = {x for e in g.edges for x in e} | {u for u, n in g.nodes.items() if n.used_by or n.focus}
        _restrict(g, linked)
    return g


def aggregate(g: Graph, opt: Options) -> Graph:
    def key(n: Node) -> str:
        return n.file if opt.level == "file" else (n.namespace or "(root)")

    groups: dict[str, list[Node]] = defaultdict(list)
    for n in g.nodes.values():
        groups[key(n)].append(n)
    nodes = {k: Node(k, k, opt.level, ns[0].file if opt.level == "file" else "", 0, "", "",
                     any(n.partial for n in ns), focus=any(n.focus for n in ns))
             for k, ns in groups.items()}
    weights: dict[tuple[str, str], int] = defaultdict(int)
    roles: dict[tuple[str, str], str] = {}
    for (s, t), r in g.edges.items():
        e = (key(g.nodes[s]), key(g.nodes[t]))
        if e[0] == e[1]:
            continue
        weights[e] += 1
        roles[e] = r if roles.get(e) in (None, r) else "both"
    out = Graph(nodes, roles, dict(weights), opt.level, g.notes)
    out.notes.append(f"edge labels: number of declaration-level references between {opt.level}s")
    if opt.reduce:
        kept = transitive_reduction(set(out.edges))
        if len(kept) < len(out.edges):
            out.notes.append(f"{len(out.edges) - len(kept)} transitive {opt.level} edges hidden (--no-reduce)")
        out.edges = {e: r for e, r in out.edges.items() if e in kept}
    if not opt.isolated:
        linked = {x for e in out.edges for x in e} | {u for u, n in out.nodes.items() if n.focus}
        out.nodes = {u: n for u, n in out.nodes.items() if u in linked}
    sizes = {k: len(v) for k, v in groups.items()}
    for n in out.nodes.values():
        n.statement = f"{sizes[n.uid]} declaration" + ("s" if sizes[n.uid] != 1 else "")
    return out


# --- output ------------------------------------------------------------------------------------

def _q(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def _short(n: Node, clustered: bool) -> str:
    if not n.name:
        return f"{n.kind} :{n.line}"
    name = n.name
    if clustered and n.namespace and name.startswith(n.namespace + "."):
        name = name[len(n.namespace) + 1:]
    return name


def _wrap(s: str, width: int = 28) -> str:
    """Break long dotted names so a node never gets wider than ~width characters."""
    if len(s) <= width:
        return s
    parts, line, out = s.split("."), "", []
    for i, p in enumerate(parts):
        piece = p + ("." if i < len(parts) - 1 else "")
        if line and len(line) + len(piece) > width:
            out.append(line)
            line = ""
        line += piece
    out.append(line)
    return "\\n".join(_q(x)[1:-1] for x in out)


def _tooltip(n: Node) -> str:
    stmt = " ".join(n.statement.split())
    if len(stmt) > 300:
        stmt = stmt[:297] + "..."
    head = f"{n.kind} {n.name or ''}".strip()
    loc = f"{n.file}:{n.line}" if n.line else n.file
    return f"{head}\n{loc}\n{stmt}".strip()


def _components(nodes: list[str], edges: list[tuple[str, str]]) -> list[list[str]]:
    parent = {u: u for u in nodes}

    def find(x: str) -> str:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for s, t in edges:
        parent[find(s)] = find(t)
    comps: dict[str, list[str]] = defaultdict(list)
    for u in nodes:
        comps[find(u)].append(u)
    return sorted(comps.values(), key=lambda c: (-len(c), min(c)))


def _layers(nodes: list[str], edges: list[tuple[str, str]]) -> dict[str, int]:
    """Longest-path layering (what `dot` does, roughly); nodes on cycles are put on layer 0."""
    succ: dict[str, list[str]] = defaultdict(list)
    indeg = {u: 0 for u in nodes}
    for s, t in edges:
        succ[s].append(t)
        indeg[t] += 1
    layer = {u: 0 for u in nodes}
    queue = deque(u for u in nodes if indeg[u] == 0)
    while queue:
        u = queue.popleft()
        for v in succ[u]:
            layer[v] = max(layer[v], layer[u] + 1)
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
    return layer


def _stack_components(g: Graph, opt: Options, clustered: bool) -> list[str]:
    """`dot` lays out disconnected components in one row, which is what makes repository graphs
    extremely wide. Distribute the components over columns (aiming at a ~3:2 picture) and chain
    the components of a column along the rank axis with invisible edges."""
    nodes = sorted(g.nodes)
    links = list(g.edges)
    if clustered:  # keep a file's cluster in one piece
        first: dict[str, str] = {}
        for u in nodes:
            f = g.nodes[u].file
            if f in first:
                links.append((first[f], u))
            else:
                first[f] = u
    comps = _components(nodes, links)
    if len(comps) < 2:
        return []
    layer = _layers(nodes, list(g.edges))
    node_w, rank_h = (1.6, 0.75) if opt.rankdir in ("TB", "BT") else (0.75, 1.6)
    target = 1.5 if opt.rankdir in ("TB", "BT") else 0.66
    size = []  # (cross-axis extent, rank-axis extent) in inches
    for c in comps:
        per: dict[int, int] = defaultdict(int)
        for u in c:
            per[layer[u]] += 1
        size.append((max(per.values()) * node_w + 0.3, (max(per) + 1) * rank_h + 0.6))

    best: tuple[float, list[list[int]]] | None = None
    order = sorted(range(len(comps)), key=lambda i: -size[i][1])
    for k in range(1, len(comps) + 1):
        cols: list[list[int]] = [[] for _ in range(k)]
        height = [0.0] * k
        for i in order:  # longest-processing-time first: tallest component into the lowest column
            j = min(range(k), key=lambda j: height[j])
            cols[j].append(i)
            height[j] += size[i][1]
        width = sum(max(size[i][0] for i in col) for col in cols if col)
        score = abs(math.log(width / max(height) / target))
        if best is None or score < best[0]:
            best = (score, cols)
    assert best is not None
    out_deg: dict[str, int] = defaultdict(int)
    in_deg: dict[str, int] = defaultdict(int)
    for s, t in g.edges:
        out_deg[s] += 1
        in_deg[t] += 1
    lines = []
    n_sep = 0
    for col in best[1]:
        for a, b in zip(col, col[1:]):
            sep = f"__stack{n_sep}"
            n_sep += 1
            lines.append(f'  "{sep}" [shape=point, style=invis, width=0, height=0, label=""];')
            ends = [u for u in comps[a] if out_deg[u] == 0] or comps[a]
            starts = [u for u in comps[b] if in_deg[u] == 0] or comps[b]
            lines += [f"  {_q(u)} -> \"{sep}\" [style=invis];" for u in ends]
            lines += [f"  \"{sep}\" -> {_q(u)} [style=invis];" for u in starts]
    return lines


def to_dot(g: Graph, opt: Options) -> str:
    agg = g.level != "decl"
    clustered = opt.clusters and not agg and not opt.raw
    L: list[str] = ["digraph dependencies {"]
    L.append(f'  graph [rankdir={opt.rankdir}, newrank=true, nodesep=0.25, ranksep=0.45, '
             f'fontname="Helvetica", fontsize=11, labelloc=t, labeljust=l, remincross=true];')
    L.append('  node [fontname="Helvetica", fontsize=10, margin="0.08,0.03", height=0.3, penwidth=1];')
    L.append('  edge [arrowsize=0.55, color="#4a4a4a"];')
    caption = ["arrows point from a declaration to what it uses; solid = proof, dashed = statement"]
    caption += g.notes
    if not g.nodes:
        caption.append("(nothing to draw: no dependencies between repository declarations in this view)")
    L.append(f"  label={_q(chr(10).join(caption))};")

    used_groups: set[str] = set()

    def node_line(n: Node) -> str:
        if agg:
            label = _wrap(n.uid.removesuffix(".lean"), 36) + f"\\n{n.statement}"
            attrs = [f'label="{label}"', 'shape=box', 'style="rounded,filled"', 'fillcolor="#eef3f8"', 'color="#3a6ea5"',
                     f"tooltip={_q(n.statement)}"]
        else:
            grp = KIND_GROUP.get(n.kind, "other")
            used_groups.add(grp)
            shape, style, fill, border = KIND_STYLE[grp]
            label = _wrap(_short(n, clustered))
            if n.used_by:
                label += f"\\n(used by {n.used_by})"
            attrs = [f'label="{label}"', f"shape={shape}", f'style="{style}"', f'fillcolor="{fill}"',
                     f'color="{border}"', f"tooltip={_q(_tooltip(n))}"]
            if n.used_by:
                attrs.append("peripheries=2")
            if n.partial:
                attrs += ['color="#c0392b"', 'fontcolor="#c0392b"']
        if n.focus:
            attrs += ["penwidth=2.5", 'fontname="Helvetica-Bold"']
        return f"{_q(n.uid)} [{', '.join(attrs)}];"

    # degree-1 leaves hanging off the same node are spread over several ranks (like `unflatten -l`)
    deg: dict[str, int] = defaultdict(int)
    for s, t in g.edges:
        deg[s] += 1
        deg[t] += 1
    minlen: dict[tuple[str, str], int] = {}
    if opt.stagger > 1 and not opt.raw:
        fan: dict[str, list[tuple[str, str]]] = defaultdict(list)
        for s, t in sorted(g.edges):
            if deg[s] == 1:
                fan[t].append((s, t))
            elif deg[t] == 1:
                fan[s].append((s, t))
        for group in fan.values():
            if len(group) > 2:
                for i, e in enumerate(group):
                    minlen[e] = 1 + i % opt.stagger

    if clustered:
        by_file: dict[str, list[Node]] = defaultdict(list)
        for n in g.nodes.values():
            by_file[n.file].append(n)
        for i, (file, ns) in enumerate(sorted(by_file.items())):
            L.append(f"  subgraph cluster_{i} {{")
            L.append(f'    label={_q(file)}; style="rounded,filled"; fillcolor="#fafafa"; color="#c8c8c8"; '
                     f'fontcolor="#555555"; fontsize=10;')
            for n in sorted(ns, key=lambda n: n.line):
                L.append("    " + node_line(n))
            L.append("  }")
    else:
        for n in sorted(g.nodes.values(), key=lambda n: (n.file, n.line, n.uid)):
            L.append("  " + node_line(n))

    for (s, t), r in sorted(g.edges.items()):
        attrs = [ROLE_STYLE[r]]
        if (s, t) in minlen:
            attrs.append(f"minlen={minlen[(s, t)]}")
        if agg:
            w = g.weights.get((s, t), 1)
            attrs += [f'label=" {w}"', "fontsize=9", 'fontcolor="#666666"',
                      f"penwidth={1 + math.log2(w) * 0.6:.2f}", f"weight={w}"]
        L.append(f"  {_q(s)} -> {_q(t)} [{', '.join(attrs)}];")

    if not opt.raw:
        L += _stack_components(g, opt, clustered)

    if used_groups and not opt.raw:
        L.append('  subgraph cluster_legend {')
        L.append('    label="legend"; style="rounded"; color="#c8c8c8"; fontcolor="#555555"; fontsize=10;')
        order = [k for k in KIND_STYLE if k in used_groups]
        for k in order:
            shape, style, fill, border = KIND_STYLE[k]
            L.append(f'    "legend:{k}" [label={_q(GROUP_TITLE[k])}, shape={shape}, style="{style}", '
                     f'fillcolor="{fill}", color="{border}"];')
        for a, b in zip(order, order[1:]):
            L.append(f'    "legend:{a}" -> "legend:{b}" [style=invis];')
        L.append("  }")
    L.append("}")
    return "\n".join(L) + "\n"


def to_json(g: Graph) -> str:
    nodes = [{"id": n.uid, "name": n.name, "kind": n.kind, "file": n.file, "line": n.line,
              **({"used_by": n.used_by} if n.used_by else {}), **({"focus": True} if n.focus else {})}
             for n in sorted(g.nodes.values(), key=lambda n: n.uid)]
    edges = [{"source": s, "target": t, "role": r, **({"weight": g.weights[(s, t)]} if g.weights else {})}
             for (s, t), r in sorted(g.edges.items())]
    return json.dumps({"level": g.level, "nodes": nodes, "edges": edges, "notes": g.notes},
                      indent=1, ensure_ascii=False) + "\n"


def render(dot_src: str, fmt: str) -> bytes:
    exe = shutil.which("dot")
    if not exe:
        raise SystemExit("error: Graphviz `dot` not found; use --format dot and render it elsewhere")
    res = subprocess.run([exe, f"-T{fmt}"], input=dot_src.encode(), capture_output=True)
    if res.returncode != 0:
        raise SystemExit("error: dot failed: " + res.stderr.decode(errors="replace"))
    return res.stdout
