"""Turn raw per-file extractor output into unified extraction records (Design.md §4)."""

from __future__ import annotations

import re
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

from .resolve import DeclEntry, Resolver
from .structure import outline, summarize


@dataclass
class RepoExtraction:
    root: str
    files: list[dict] = field(default_factory=list)        # per-file metadata
    records: list[dict] = field(default_factory=list)      # unified declaration records
    aux_names: list[dict] = field(default_factory=list)
    warnings: list[dict] = field(default_factory=list)


def _binder_display(p: dict) -> str:
    text = p.get("text", "")
    if p.get("binder") == "explicit" and text.startswith("(") and text.endswith(")"):
        return text[1:-1]
    return text


_SUBSCRIPTS = set("₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢⱼᵣᵤᵥ")


def is_strict_auto_bound_name(name: str) -> bool:
    """Lean's strict auto-bound rule: one character plus digits/subscripts/`_`/`'`."""
    if not name or "." in name:
        return False
    return all(c.isdigit() or c in _SUBSCRIPTS or c in "_'" for c in name[1:])


def project_auto_implicit(root: Path) -> bool:
    """`autoImplicit` default from the Lake configuration (Lean's own default is true).

    Only reads the literal option setting; the lakefile is not executed.
    """
    toml = root / "lakefile.toml"
    if toml.exists():
        try:
            cfg = tomllib.loads(toml.read_text(encoding="utf-8"))
        except (OSError, tomllib.TOMLDecodeError):
            cfg = {}
        opts = dict(cfg.get("leanOptions", {}))
        for lib in cfg.get("lean_lib", []):
            opts.update(lib.get("leanOptions", {}))
        if isinstance(opts.get("autoImplicit"), bool):
            return opts["autoImplicit"]
    lean = root / "lakefile.lean"
    if lean.exists():
        m = re.search(r"`autoImplicit\s*,\s*(true|false)", lean.read_text(encoding="utf-8"))
        if m:
            return m.group(1) == "true"
    return True


def _import_closures(raw_files: list[dict]) -> dict[str, set[str]]:
    file_of = {f["module"]: f["file"] for f in raw_files}
    deps = {f["file"]: [file_of[i] for i in f.get("imports", []) if i in file_of] for f in raw_files}
    closure: dict[str, set[str]] = {}

    def visit(fn: str, stack: set[str]) -> set[str]:
        if fn in closure:
            return closure[fn]
        stack.add(fn)
        acc: set[str] = set()
        for d in deps.get(fn, []):
            if d in stack:
                continue
            acc.add(d)
            acc |= visit(d, stack)
        stack.discard(fn)
        closure[fn] = acc
        return acc

    for f in raw_files:
        visit(f["file"], set())
    return closure


def build_records(root: Path, raw_files: list[dict], core: set[str]) -> RepoExtraction:
    out = RepoExtraction(root=str(root))
    resolver = Resolver(core=core, import_closure=_import_closures(raw_files))
    modules = {f["module"] for f in raw_files}
    core_roots = ("Init", "Lean", "Std", "Lake")
    for f in raw_files:
        if any(i not in modules and i.split(".")[0] not in core_roots for i in f.get("imports", [])):
            resolver.external_files.add(f["file"])
    # files importing (transitively) such files see external names too
    for f in raw_files:
        if resolver.import_closure.get(f["file"], set()) & resolver.external_files:
            resolver.external_files.add(f["file"])

    # 1. repository-wide declaration table
    name_count = Counter(d["name"] for f in raw_files for d in f.get("declarations", []) if d["name"])
    for f in raw_files:
        for d in f.get("declarations", []):
            d["file"] = f["file"]
            if d["name"] and name_count[d["name"]] == 1:
                d["uid"] = d["name"]
            elif d["name"]:  # same name declared in several files (e.g. exercise and solution copies)
                d["uid"] = f"{d['name']}@{f['file']}:{d['start_line']}"
            else:
                d["uid"] = f"{f['file']}:{d['start_line']}"
            if d["name"]:
                resolver.add_repo_name(d["name"], DeclEntry(d["uid"], d["name"], f["file"], d["start_line"]))
        by_name: dict[str, dict] = {}
        for d in f.get("declarations", []):
            by_name.setdefault(d["name"], d)  # first declaration of that name in the file
        for a in f.get("aux_names", []):
            a["file"] = f["file"]
            parent = by_name.get(a["parent"])
            uid, line = (parent["uid"], parent["start_line"]) if parent else (a["parent"], 0)
            resolver.add_repo_name(a["name"], DeclEntry(uid, a["name"], f["file"], line))
            out.aux_names.append(a)

    # 2. per-declaration resolution and summaries
    auto_default = project_auto_implicit(root)
    for f in raw_files:
        warnings = f.get("warnings", [])
        out.warnings += [{"file": f["file"], **w} for w in warnings]
        out.files.append({"file": f["file"], "module": f["module"], "imports": f.get("imports", []),
                          "declarations": len(f.get("declarations", [])), "warnings": len(warnings)})
        for d in f.get("declarations", []):
            out.records.append(_record(d, f["file"], resolver, auto_default))
    return out


def _record(d: dict, file: str, resolver: Resolver, auto_default: bool = True) -> dict:
    ns, opens = d.get("namespace", ""), d.get("opens", [])
    locals_: set[str] = set(d.get("locals", []))
    for p in d.get("parameters", []) + d.get("context_variables", []):
        locals_.update(p.get("names", []))
    patterns = set(d.get("pattern_idents", []))
    self_name = d.get("name")
    auto_implicit = d.get("auto_implicit")
    if auto_implicit is None:
        auto_implicit = auto_default
    auto_bound: list[str] = []
    cache: dict[tuple[str, int], dict | None] = {}

    def resolve(raw: str, line: int, role: str = "proof") -> dict | None:
        key = (raw, line)
        if key in cache:
            return cache[key]
        head = raw.split(".")[0]
        result: dict | None
        if head in locals_:
            result = None
        else:
            r = resolver.resolve(raw, ns, opens, file, line)
            if r.origin == "unresolved" and raw in patterns:
                result = None  # pattern variable
            elif (r.origin == "unresolved" and role == "statement" and auto_implicit
                  and is_strict_auto_bound_name(raw)):
                # unbound single-letter name in the header with autoImplicit on
                auto_bound.append(raw)
                locals_.add(raw)
                result = {"raw": raw, "name": raw, "origin": "auto_bound", "via_field": False,
                          "ambiguous": False, "target_uid": None}
            else:
                result = {"raw": raw, "name": r.resolved or raw, "origin": r.origin,
                          "via_field": r.via_field, "ambiguous": r.ambiguous, "target_uid": r.uid}
                if r.resolved and r.resolved == self_name:
                    result["origin"] = "self"
        cache[key] = result
        return result

    def deps(refs: list[dict], role: str) -> tuple[list[str], list[dict]]:
        names: list[str] = []
        detail: list[dict] = []
        for ref in refs:
            r = resolve(ref["name"], ref["line"], role)
            if r is None:
                continue
            detail.append({**r, "role": role, "line": ref["line"]})
            if r["origin"] not in ("self", "auto_bound") and r["name"] not in names:
                names.append(r["name"])
        return names, detail

    stmt_deps, stmt_detail = deps(d.get("statement_refs", []), "statement")
    proof_deps, proof_detail = deps(d.get("proof_refs", []), "proof")

    line0 = d.get("start_line", 0)

    def step_resolver(raw: str) -> dict | None:  # refs inside proof steps carry no line of their own
        return resolve(raw, line0)

    structure = summarize(d.get("proof"), step_resolver)
    steps = structure.pop("steps") if structure else None
    unresolved = sorted({r["raw"] for r in stmt_detail + proof_detail if r["origin"] == "unresolved"})

    return {
        "uid": d["uid"],
        "name": d.get("name"),
        "kind": d.get("kind"),
        "file": file,
        "location": f"{d.get('start_line')}-{d.get('end_line')}",
        "start_line": d.get("start_line"),
        "end_line": d.get("end_line"),
        "namespace": ns,
        "opens": opens,
        "doc": d.get("doc"),
        "attributes": d.get("modifiers", {}).get("attributes", []),
        "modifiers": d.get("modifiers", {}).get("flags", []),
        "statement": d.get("statement"),
        "signature": d.get("signature"),
        "parameters": [_binder_display(p) for p in d.get("parameters", [])],
        "parameters_detail": d.get("parameters", []),
        "context_variables": [p.get("text") for p in d.get("context_variables", [])],
        "auto_bound_implicits": list(dict.fromkeys(auto_bound)),
        "statement_dependencies": stmt_deps,
        "proof_dependencies": proof_deps,
        "unresolved_references": unresolved,
        "references": stmt_detail + proof_detail,
        "proof_structure": structure,
        "proof_tree": steps,
        "proof_outline": outline(d.get("proof"), step_resolver),
        "parse_status": d.get("parse_status"),
        "parse_error": d.get("parse_error"),
        "source": d.get("source"),
    }
