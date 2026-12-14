"""Interactive web explorer for an extraction database.

    python -m lean_pipeline serve DB [--port 8000] [--host 127.0.0.1]

A small standard-library HTTP server: the single-page frontend (``web/index.html``) talks to a JSON API
that queries the SQLite database on demand. The database is opened read-only, so even the full mathlib
database (~2 GB) is never loaded into memory; only the file list, the namespace list and the
constructor/field table are cached at startup.
"""

from __future__ import annotations

import json
import sqlite3
import sys
import threading
import time
from collections import defaultdict
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

STATIC = Path(__file__).with_name("web")
ROOT_NS = (None, "", "[anonymous]")
MAX_GRAPH_NODES = 400


class Explorer:
    """Query layer. One SQLite connection per thread, opened read-only."""

    def __init__(self, db: Path):
        self.db = db.resolve()
        self._local = threading.local()
        con = self.con
        self.root = (con.execute("SELECT value FROM meta WHERE key='root'").fetchone() or [""])[0]
        # Files and their import graph (small: ~9k rows for mathlib).
        self.files: dict[str, dict] = {}
        self.module_to_path: dict[str, str] = {}
        for path, module, imports, nd, nw in con.execute("SELECT * FROM files"):
            self.files[path] = {"path": path, "module": module, "imports": json.loads(imports or "[]"),
                                "declarations": nd, "warnings": nw}
            self.module_to_path[module] = path
        self.imported_by: dict[str, list[str]] = defaultdict(list)
        for path, f in self.files.items():
            for m in f["imports"]:
                if m in self.module_to_path:
                    self.imported_by[self.module_to_path[m]].append(path)
        # Constructors/fields: a use of `T.mk` is an edge to `T`.
        self.aux_by_parent: dict[str, list[str]] = defaultdict(list)
        self.aux: dict[str, dict] = {}
        for name, kind, parent, file in con.execute("SELECT * FROM aux_names"):
            self.aux_by_parent[parent].append(name)
            self.aux[name] = {"name": name, "kind": kind, "parent": parent, "file": file}
        # Namespaces (with declaration counts), for the namespace tree.
        self.namespaces: dict[str, int] = {}
        # Lean renders the root namespace as `[anonymous]`; store it as "".
        for ns, n in con.execute("SELECT namespace, COUNT(*) FROM declarations GROUP BY namespace"):
            key = "" if ns in ROOT_NS else ns
            self.namespaces[key] = self.namespaces.get(key, 0) + n
        self.ns_children: dict[str, set[str]] = defaultdict(set)
        self.ns_total: dict[str, int] = defaultdict(int)  # declarations in the namespace and below
        for ns, n in list(self.namespaces.items()):
            parts = ns.split(".") if ns else []
            self.ns_total[""] += n
            for i in range(len(parts)):
                self.ns_children[".".join(parts[:i])].add(".".join(parts[:i + 1]))
                self.ns_total[".".join(parts[:i + 1])] += n
        self._cache: dict[str, object] = {}

    @property
    def con(self) -> sqlite3.Connection:
        c = getattr(self._local, "con", None)
        if c is None:
            c = sqlite3.connect(f"file:{self.db}?mode=ro", uri=True, check_same_thread=False)
            c.row_factory = sqlite3.Row
            self._local.con = c
        return c

    def q(self, sql: str, args=()) -> list[dict]:
        return [dict(r) for r in self.con.execute(sql, args)]

    # ---- helpers -----------------------------------------------------------------------------------

    def _target_names(self, uid: str) -> list[str]:
        """Names whose references count as references to `uid` (itself + its constructors/fields)."""
        return [uid] + self.aux_by_parent.get(uid, [])

    def _users_sql(self, uid: str, extra: str = "") -> tuple[str, list]:
        # `refs_target` indexes resolved_name; target_uid is not indexed, so go through the names.
        names = self._target_names(uid)
        ph = ",".join("?" * len(names))
        return (f"FROM refs r JOIN declarations d ON d.id = r.decl_id WHERE r.resolved_name IN ({ph}) "
                f"AND r.origin = 'repo' AND r.target_uid = ? AND d.uid <> ? {extra}", names + [uid, uid])

    def used_by_count(self, uid: str) -> int:
        sql, args = self._users_sql(uid)
        return self.con.execute("SELECT COUNT(DISTINCT r.decl_id) " + sql, args).fetchone()[0]

    def _brief(self, uids) -> dict[str, dict]:
        uids = list(set(uids))
        out = {}
        for i in range(0, len(uids), 500):
            chunk = uids[i:i + 500]
            for r in self.q(f"SELECT uid, name, kind, file, start_line, namespace, parse_status, main_strategy "
                            f"FROM declarations WHERE uid IN ({','.join('?' * len(chunk))})", chunk):
                out[r["uid"]] = r
        return out

    # ---- endpoints ---------------------------------------------------------------------------------

    def overview(self, _p) -> dict:
        if "overview" in self._cache:
            return self._cache["overview"]
        q = self.q
        res = {
            "db": str(self.db), "root": self.root,
            "counts": {
                "files": len(self.files),
                "declarations": q("SELECT COUNT(*) n FROM declarations")[0]["n"],
                "references": q("SELECT COUNT(*) n FROM refs")[0]["n"],
                "warnings": q("SELECT COUNT(*) n FROM warnings")[0]["n"],
                "partial": q("SELECT COUNT(*) n FROM declarations WHERE parse_status <> 'ok'")[0]["n"],
                "namespaces": len(self.namespaces),
            },
            "kinds": q("SELECT kind k, COUNT(*) n FROM declarations GROUP BY 1 ORDER BY 2 DESC"),
            "strategies": q("SELECT main_strategy k, COUNT(*) n FROM declarations WHERE main_strategy IS NOT NULL "
                            "GROUP BY 1 ORDER BY 2 DESC"),
            "tactics": q("SELECT tactic k, COUNT(*) n FROM tactics WHERE tactic NOT LIKE 'term:%' "
                         "GROUP BY 1 ORDER BY 2 DESC LIMIT 25"),
            "origins": q("SELECT origin k, COUNT(*) n FROM refs GROUP BY 1 ORDER BY 2 DESC"),
            "warning_kinds": q("SELECT kind k, COUNT(*) n FROM warnings GROUP BY 1 ORDER BY 2 DESC"),
            "top_namespaces": sorted(({"k": c, "n": self.ns_total[c]} for c in self.ns_children[""]),
                                     key=lambda x: -x["n"])[:25],
            "largest_files": sorted(({"k": p, "n": f["declarations"]} for p, f in self.files.items()),
                                    key=lambda x: -x["n"])[:15],
            "most_imported": sorted(({"k": p, "n": len(v)} for p, v in self.imported_by.items()),
                                    key=lambda x: -x["n"])[:15],
        }
        self._cache["overview"] = res
        return res

    def most_used(self, _p) -> list:
        # One pass over the repo references; slow on mathlib (~seconds), so cached.
        if "most_used" not in self._cache:
            rows = self.q("SELECT target_uid uid, COUNT(DISTINCT decl_id) n FROM refs WHERE origin='repo' "
                          "AND target_uid IS NOT NULL GROUP BY 1 ORDER BY 2 DESC LIMIT 40")
            brief = self._brief(r["uid"] for r in rows)
            self._cache["most_used"] = [{**brief.get(r["uid"], {"uid": r["uid"]}), "n": r["n"]} for r in rows]
        return self._cache["most_used"]

    def search(self, p) -> dict:
        text = p.get("q", "").strip()
        limit = min(int(p.get("limit", 50)), 500)
        kind = p.get("kind", "")
        if not text:
            return {"declarations": [], "files": [], "namespaces": [], "tactics": []}
        kind_sql, kind_args = (" AND kind = ?", [kind]) if kind else ("", [])
        cols = "uid, name, kind, file, start_line, namespace, parse_status"
        # Exact and suffix matches first (`add_comm` finds `Nat.add_comm`), then substrings.
        decls = self.q(f"SELECT {cols} FROM declarations WHERE (name = ? OR uid = ?){kind_sql} LIMIT ?",
                       [text, text, *kind_args, limit])
        seen = {d["uid"] for d in decls}
        if len(decls) < limit:
            for d in self.q(f"SELECT {cols} FROM declarations WHERE name LIKE ? ESCAPE '\\'{kind_sql} "
                            f"ORDER BY length(name) LIMIT ?",
                            ["%" + _like(text) + "%", *kind_args, limit * 4]):
                if d["uid"] not in seen:
                    seen.add(d["uid"])
                    decls.append(d)
            low = text.lower()
            decls.sort(key=lambda d: (d["name"] != text, not (d["name"] or "").endswith("." + text),
                                      not (d["name"] or "").lower().rsplit(".", 1)[-1].startswith(low),
                                      len(d["name"] or "")))
            decls = decls[:limit]
        low = text.lower()
        files = [f for p_, f in self.files.items() if low in p_.lower() or low in (f["module"] or "").lower()]
        files.sort(key=lambda f: len(f["path"]))
        nss = sorted((ns for ns in self.namespaces if ns and low in ns.lower()), key=len)
        tac = self.q("SELECT tactic k, COUNT(*) n FROM tactics WHERE tactic LIKE ? ESCAPE '\\' "
                     "GROUP BY 1 ORDER BY 2 DESC LIMIT 10", ["%" + _like(text) + "%"]) if len(text) >= 2 else []
        return {"declarations": decls,
                "files": [{"path": f["path"], "module": f["module"], "declarations": f["declarations"]}
                          for f in files[:20]],
                "namespaces": [{"name": ns, "declarations": self.namespaces[ns]} for ns in nss[:20]],
                "tactics": tac}

    def decl(self, p) -> dict:
        uid = p["uid"]
        rows = self.q("SELECT * FROM declarations WHERE uid = ?", [uid])
        if not rows:
            aux = self.aux.get(uid)
            if aux:
                return {"redirect": aux["parent"], "aux": aux}
            rows = self.q("SELECT * FROM declarations WHERE name = ? OR name LIKE ? ESCAPE '\\' LIMIT 20",
                          [uid, "%." + _like(uid)])
            if len(rows) != 1:
                return {"error": f"no declaration {uid!r}", "candidates": [r["uid"] for r in rows]}
        d = rows[0]
        rec = json.loads(d.pop("record"))
        did = d["id"]
        # Outgoing references, grouped by target.
        deps: dict[tuple, dict] = {}
        for r in self.q("SELECT role, raw_name, resolved_name, origin, via_field, ambiguous, line, target_uid "
                        "FROM refs WHERE decl_id = ? ORDER BY line", [did]):
            if r["origin"] in ("self", "auto_bound"):
                continue
            key = (r["origin"], r["target_uid"] or r["resolved_name"])
            e = deps.setdefault(key, {"name": r["resolved_name"], "target": r["target_uid"], "origin": r["origin"],
                                      "roles": [], "lines": [], "via_field": False, "ambiguous": False,
                                      "count": 0})
            e["count"] += 1
            if r["role"] not in e["roles"]:
                e["roles"].append(r["role"])
            if r["line"] not in e["lines"]:
                e["lines"].append(r["line"])
            e["via_field"] |= bool(r["via_field"])
            e["ambiguous"] |= bool(r["ambiguous"])
        brief = self._brief(e["target"] for e in deps.values() if e["target"])
        for e in deps.values():
            if e["target"] in brief:
                e["kind"] = brief[e["target"]]["kind"]
                e["file"] = brief[e["target"]]["file"]
        return {
            "decl": d, "record": rec,
            "parameters": self.q("SELECT position, binder, names, type, text FROM parameters WHERE decl_id = ? "
                                 "ORDER BY position", [did]),
            "tactics": self.q("SELECT position, tactic, depth, line, text FROM tactics WHERE decl_id = ? "
                              "ORDER BY position LIMIT 2000", [did]),
            "assertions": self.q("SELECT kind, name, type, line FROM assertions WHERE decl_id = ?", [did]),
            "branches": self.q("SELECT position, label, vars, line FROM branches WHERE decl_id = ? ORDER BY position",
                               [did]),
            "members": [self.aux[n] for n in self.aux_by_parent.get(d["uid"], [])],
            "deps": sorted(deps.values(), key=lambda e: ({"repo": 0, "core": 1}.get(e["origin"], 2), e["name"])),
            "used_by_count": self.used_by_count(d["uid"]),
            "warnings": self.q("SELECT line, col, kind, message FROM warnings WHERE file = ? AND line BETWEEN ? AND ?",
                               [d["file"], d["start_line"], d["end_line"]]),
        }

    def users(self, p) -> dict:
        uid = p["uid"]
        offset, limit = int(p.get("offset", 0)), min(int(p.get("limit", 100)), 1000)
        role = p.get("role", "")
        extra = " AND r.role = ?" if role in ("statement", "proof") else ""
        sql, args = self._users_sql(uid, extra)
        if extra:
            args.append(role)
        rows = self.q("SELECT d.uid, d.name, d.kind, d.file, d.start_line, group_concat(DISTINCT r.role) roles "
                      + sql + " GROUP BY d.id ORDER BY d.file, d.start_line LIMIT ? OFFSET ?",
                      args + [limit, offset])
        total = self.con.execute("SELECT COUNT(DISTINCT r.decl_id) " + sql, args).fetchone()[0]
        return {"total": total, "offset": offset, "users": rows}

    def file(self, p) -> dict:
        path = p["path"]
        f = self.files.get(path)
        if f is None:
            path = self.module_to_path.get(path, path)
            f = self.files.get(path)
        if f is None:
            return {"error": f"no file {path!r}"}
        decls = self.q("SELECT uid, name, kind, start_line, end_line, namespace, parse_status, main_strategy "
                       "FROM declarations WHERE file = ? ORDER BY start_line", [path])
        # Which other files this file's declarations use, and which files use them.
        uses = self.q("SELECT t.file, COUNT(*) n FROM declarations d JOIN refs r ON r.decl_id = d.id "
                      "JOIN declarations t ON t.uid = r.target_uid WHERE d.file = ? AND r.origin = 'repo' "
                      "AND t.file <> ? GROUP BY t.file ORDER BY n DESC LIMIT 60", [path, path])
        return {
            "file": f,
            "imports": [{"module": m, "path": self.module_to_path.get(m)} for m in f["imports"]],
            "imported_by": sorted(self.imported_by.get(path, [])),
            "declarations": decls,
            "uses_files": uses,
            "warnings": self.q("SELECT line, col, kind, message FROM warnings WHERE file = ? ORDER BY line", [path]),
        }

    def namespace(self, p) -> dict:
        ns = p.get("ns", "")
        children = [{"name": c, "own": self.namespaces.get(c, 0), "total": self.ns_total[c]}
                    for c in sorted(self.ns_children.get(ns, ()))]
        limit = min(int(p.get("limit", 1000)), 5000)
        where = "namespace = ?" if ns else "(namespace IS NULL OR namespace IN ('', '[anonymous]'))"
        decls = self.q(f"SELECT uid, name, kind, file, start_line, parse_status FROM declarations "
                       f"WHERE {where} ORDER BY name LIMIT ?", ([ns] if ns else []) + [limit])
        files = defaultdict(int)
        for d in decls:
            files[d["file"]] += 1
        return {"namespace": ns, "children": children, "declarations": decls, "count": self.namespaces.get(ns, 0),
                "files": sorted(({"path": k, "n": v} for k, v in files.items()), key=lambda x: -x["n"])}

    def tactic(self, p) -> dict:
        name = p["name"]
        offset, limit = int(p.get("offset", 0)), min(int(p.get("limit", 200)), 1000)
        total = self.con.execute("SELECT COUNT(*), COUNT(DISTINCT decl_id) FROM tactics WHERE tactic = ?",
                                 [name]).fetchone()
        decls = self.q("SELECT d.uid, d.name, d.kind, d.file, d.start_line, COUNT(*) uses FROM tactics t "
                       "JOIN declarations d ON d.id = t.decl_id WHERE t.tactic = ? GROUP BY d.id "
                       "ORDER BY uses DESC, d.name LIMIT ? OFFSET ?", [name, limit, offset])
        examples = self.q("SELECT t.text, t.line, d.uid, d.file FROM tactics t JOIN declarations d ON d.id = t.decl_id "
                          "WHERE t.tactic = ? AND t.text IS NOT NULL LIMIT 12", [name])
        main = self.q("SELECT main_strategy k, COUNT(*) n FROM declarations WHERE main_tactic = ? "
                      "GROUP BY 1 ORDER BY 2 DESC", [name])
        return {"tactic": name, "uses": total[0], "declarations_total": total[1], "offset": offset,
                "declarations": decls, "examples": examples, "as_main_tactic": main}

    def warnings(self, p) -> dict:
        offset, limit = int(p.get("offset", 0)), min(int(p.get("limit", 200)), 2000)
        kind = p.get("kind", "")
        where, args = ("WHERE kind = ?", [kind]) if kind else ("", [])
        return {"total": self.con.execute(f"SELECT COUNT(*) FROM warnings {where}", args).fetchone()[0],
                "offset": offset,
                "warnings": self.q(f"SELECT * FROM warnings {where} ORDER BY file, line LIMIT ? OFFSET ?",
                                   args + [limit, offset])}

    # ---- graphs ------------------------------------------------------------------------------------

    def graph(self, p) -> dict:
        """Neighbourhood of one or more declarations: BFS over repository references.

        Per node, at most `fanout` neighbours per direction are followed (hubs such as `Nat` have
        thousands of users); the number left out is reported as `hidden_deps`/`hidden_users`.
        """
        seeds = [s for s in p.get("uid", "").split("\n") if s]
        depth = max(0, min(int(p.get("depth", 1)), 4))
        direction = p.get("dir", "both")
        role = p.get("role", "all")
        fanout = max(1, min(int(p.get("fanout", 25)), 500))
        max_nodes = min(int(p.get("max", 150)), MAX_GRAPH_NODES)
        examples = p.get("examples", "0") == "1"
        role_sql = " AND r.role = ?" if role in ("statement", "proof") else ""
        role_args = [role] if role_sql else []
        kind_sql = "" if examples else " AND d.kind <> 'example'"

        nodes: dict[str, int] = {}  # uid -> distance
        for s in seeds:
            nodes[s] = 0
        hidden: dict[str, dict] = defaultdict(lambda: {"deps": 0, "users": 0})
        frontier = list(seeds)
        truncated = False
        for dist in range(1, depth + 1):
            nxt = []
            for uid in frontier:
                if direction in ("deps", "both"):
                    rows = self.con.execute(
                        "SELECT DISTINCT r.target_uid FROM refs r JOIN declarations d ON d.id = r.decl_id "
                        "WHERE d.uid = ? AND r.origin = 'repo' AND r.target_uid IS NOT NULL "
                        "AND r.target_uid <> ?" + role_sql, [uid, uid, *role_args]).fetchall()
                    if len(rows) > fanout:
                        hidden[uid]["deps"] = len(rows) - fanout
                    for (t,) in rows[:fanout]:
                        if t not in nodes:
                            if len(nodes) >= max_nodes:
                                truncated = True
                                break
                            nodes[t] = dist
                            nxt.append(t)
                if direction in ("users", "both"):
                    sql, args = self._users_sql(uid, role_sql + kind_sql)
                    rows = self.con.execute("SELECT DISTINCT d.uid " + sql + " LIMIT ?",
                                            args + role_args + [fanout + 1]).fetchall()
                    if len(rows) > fanout:
                        hidden[uid]["users"] = self.used_by_count(uid) - fanout
                    for (s,) in rows[:fanout]:
                        if s not in nodes:
                            if len(nodes) >= max_nodes:
                                truncated = True
                                break
                            nodes[s] = dist
                            nxt.append(s)
            frontier = nxt
        return self._graph_payload(nodes, hidden, role_sql, role_args, truncated)

    def _graph_payload(self, nodes, hidden, role_sql="", role_args=(), truncated=False) -> dict:
        uids = list(nodes)
        brief = self._brief(uids)
        edges = []
        for i in range(0, len(uids), 400):
            chunk = uids[i:i + 400]
            ph = ",".join("?" * len(chunk))
            for src, tgt, roles in self.con.execute(
                    f"SELECT d.uid, r.target_uid, group_concat(DISTINCT r.role) FROM refs r "
                    f"JOIN declarations d ON d.id = r.decl_id WHERE d.uid IN ({ph}) AND r.origin = 'repo' "
                    f"AND r.target_uid <> d.uid{role_sql} GROUP BY d.uid, r.target_uid", [*chunk, *role_args]):
                if tgt in nodes:
                    edges.append({"source": src, "target": tgt, "roles": roles.split(",")})
        out_nodes = []
        for uid, dist in nodes.items():
            b = brief.get(uid, {"uid": uid, "name": uid, "kind": "?"})
            out_nodes.append({**b, "dist": dist, "hidden_deps": hidden[uid]["deps"] if uid in hidden else 0,
                              "hidden_users": hidden[uid]["users"] if uid in hidden else 0})
        return {"nodes": out_nodes, "edges": edges, "truncated": truncated}

    def file_graph(self, p) -> dict:
        """Import graph around a file (module level)."""
        seeds = [s for s in p.get("path", "").split("\n") if s in self.files]
        depth = max(0, min(int(p.get("depth", 1)), 6))
        direction = p.get("dir", "both")
        fanout = max(1, min(int(p.get("fanout", 40)), 1000))
        max_nodes = min(int(p.get("max", 200)), MAX_GRAPH_NODES)
        nodes = {s: 0 for s in seeds}
        frontier, truncated = list(seeds), False
        hidden: dict[str, dict] = {}
        for dist in range(1, depth + 1):
            nxt = []
            for path in frontier:
                neigh = []
                if direction in ("deps", "both"):
                    imps = [self.module_to_path[m] for m in self.files[path]["imports"] if m in self.module_to_path]
                    neigh += imps[:fanout]
                    if len(imps) > fanout:
                        hidden.setdefault(path, {"deps": 0, "users": 0})["deps"] = len(imps) - fanout
                if direction in ("users", "both"):
                    ib = self.imported_by.get(path, [])
                    neigh += ib[:fanout]
                    if len(ib) > fanout:
                        hidden.setdefault(path, {"deps": 0, "users": 0})["users"] = len(ib) - fanout
                for n in neigh:
                    if n not in nodes:
                        if len(nodes) >= max_nodes:
                            truncated = True
                            break
                        nodes[n] = dist
                        nxt.append(n)
            frontier = nxt
        edges = []
        for path in nodes:
            for m in self.files[path]["imports"]:
                t = self.module_to_path.get(m)
                if t in nodes:
                    edges.append({"source": path, "target": t, "roles": ["import"]})
        out = []
        for path, dist in nodes.items():
            f = self.files[path]
            h = hidden.get(path, {"deps": 0, "users": 0})
            out.append({"uid": path, "name": f["module"], "kind": "file", "file": path, "dist": dist,
                        "declarations": f["declarations"], "imports": len(f["imports"]),
                        "imported_by": len(self.imported_by.get(path, [])),
                        "hidden_deps": h["deps"], "hidden_users": h["users"]})
        return {"nodes": out, "edges": edges, "truncated": truncated}


def _like(s: str) -> str:
    return s.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")


ROUTES = {
    "/api/overview": "overview", "/api/most_used": "most_used", "/api/search": "search", "/api/decl": "decl",
    "/api/users": "users", "/api/file": "file", "/api/namespace": "namespace", "/api/tactic": "tactic",
    "/api/warnings": "warnings", "/api/graph": "graph", "/api/file_graph": "file_graph",
}


def make_handler(ex: Explorer, verbose: bool):
    class Handler(BaseHTTPRequestHandler):
        server_version = "lean-pipeline"

        def log_message(self, fmt, *args):  # noqa: D401 - quieter default logging
            if verbose:
                super().log_message(fmt, *args)

        def _send(self, status, body: bytes, ctype: str):
            self.send_response(status)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            url = urlparse(self.path)
            if url.path in ("/", "/index.html"):
                return self._send(HTTPStatus.OK, (STATIC / "index.html").read_bytes(), "text/html; charset=utf-8")
            method = ROUTES.get(url.path)
            if method is None:
                return self._send(HTTPStatus.NOT_FOUND, b'{"error":"not found"}', "application/json")
            params = {k: v[-1] for k, v in parse_qs(url.query, keep_blank_values=True).items()}
            t0 = time.time()
            try:
                res = getattr(ex, method)(params)
                status = HTTPStatus.OK
            except (KeyError, ValueError) as e:
                res, status = {"error": f"bad request: {e}"}, HTTPStatus.BAD_REQUEST
            except sqlite3.Error as e:
                res, status = {"error": f"database error: {e}"}, HTTPStatus.INTERNAL_SERVER_ERROR
            if verbose:
                print(f"  {url.path} {time.time() - t0:.3f}s", file=sys.stderr)
            self._send(status, json.dumps(res, ensure_ascii=False).encode(), "application/json; charset=utf-8")

    return Handler


def serve(db: Path, host: str = "127.0.0.1", port: int = 8000, verbose: bool = False) -> None:
    t0 = time.time()
    ex = Explorer(db)
    print(f"[lean-pipeline] loaded {db} ({len(ex.files)} files, {len(ex.namespaces)} namespaces) "
          f"in {time.time() - t0:.1f}s", file=sys.stderr)
    httpd = ThreadingHTTPServer((host, port), make_handler(ex, verbose))
    httpd.daemon_threads = True
    print(f"[lean-pipeline] serving on http://{host}:{httpd.server_address[1]}/  (Ctrl-C to stop)", file=sys.stderr)
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        httpd.server_close()
