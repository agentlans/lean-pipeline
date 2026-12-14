"""Command-line interface.

    python -m lean_pipeline extract REPO [--db out.sqlite] [--jsonl out.jsonl]
    python -m lean_pipeline show DB NAME
    python -m lean_pipeline graph DB [--format dot|json|svg] [--focus NAME] [--level decl|file|namespace] ...
    python -m lean_pipeline stats DB
    python -m lean_pipeline serve DB [--port 8000]
"""

from __future__ import annotations

import argparse
import json
import sqlite3
import sys
import time
from pathlib import Path

from . import graph, runner
from .db import write_db
from .pipeline import build_records

PROGRESS_MIN_FILES = 50  # below this, parsing is quick enough that a bar is just noise


def _progress(it, total: int, enabled: bool, desc: str):
    """Wrap `it` in a tqdm bar if tqdm is installed, stderr is a terminal and the job is large.

    tqdm is an optional extra: the pipeline itself stays standard-library only.
    """
    if not enabled or total < PROGRESS_MIN_FILES or not sys.stderr.isatty():
        return it
    try:
        from tqdm import tqdm
    except ImportError:
        return it
    return tqdm(it, total=total, desc=desc, unit="file", file=sys.stderr, leave=False)


def cmd_extract(args: argparse.Namespace) -> int:
    root = Path(args.repo).resolve()
    if not root.is_dir():
        print(f"error: {root} is not a directory", file=sys.stderr)
        return 2
    t0 = time.time()
    runner.ensure_built(rebuild=args.rebuild)
    files = runner.find_lean_files(root)
    if not files:
        print(f"error: no .lean files under {root}", file=sys.stderr)
        return 2
    print(f"[lean-pipeline] parsing {len(files)} files under {root}", file=sys.stderr)
    raw = list(_progress(runner.run_extractor(root, files), len(files),
                         not (args.quiet or args.no_progress), "parsing"))
    core = runner.core_names()
    ext = build_records(root, raw, core)

    # Problems are reported as warnings; extraction always continues.
    if not args.quiet:
        for w in ext.warnings:
            print(f"warning: {w['file']}:{w.get('line')}:{w.get('col')}: [{w.get('kind')}] {w.get('message')}",
                  file=sys.stderr)

    db = Path(args.db) if args.db else Path(root.name + ".sqlite")
    write_db(db, ext)
    if args.jsonl:
        with open(args.jsonl, "w", encoding="utf-8") as fh:
            for rec in ext.records:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")

    n_partial = sum(1 for r in ext.records if r["parse_status"] != "ok")
    n_refs = sum(len(r["references"]) for r in ext.records)
    n_unres = sum(1 for r in ext.records for x in r["references"] if x["origin"] == "unresolved")
    files_warn = sum(1 for f in ext.files if f["warnings"])
    print(f"[lean-pipeline] {len(ext.records)} declarations from {len(ext.files)} files "
          f"in {time.time() - t0:.1f}s -> {db}" + (f", {args.jsonl}" if args.jsonl else ""), file=sys.stderr)
    print(f"[lean-pipeline] {len(ext.warnings)} warnings in {files_warn} files; "
          f"{n_partial} declarations only partially parsed; "
          f"{n_unres}/{n_refs} references unresolved (outside repo and Lean core)", file=sys.stderr)
    return 0


def _connect(path: str) -> sqlite3.Connection:
    if not Path(path).exists():
        raise SystemExit(f"error: database {path} not found")
    return sqlite3.connect(path)


def cmd_show(args: argparse.Namespace) -> int:
    con = _connect(args.db)
    rows = con.execute("SELECT record FROM declarations WHERE uid = ? OR name = ? OR name LIKE ?",
                       (args.name, args.name, "%." + args.name)).fetchall()
    if not rows:
        print(f"no declaration matching {args.name!r}", file=sys.stderr)
        return 1
    for (rec_json,) in rows:
        rec = json.loads(rec_json)
        if args.json:
            print(json.dumps(rec, indent=2, ensure_ascii=False))
            continue
        ps = rec.get("proof_structure") or {}
        print(f"Name: {rec['name'] or '(anonymous ' + rec['kind'] + ')'}")
        print(f"Kind: {rec['kind']}")
        print(f"File: {rec['file']}:{rec['location']}")
        if rec["parameters"]:
            print("Parameters: " + "  ".join(rec["parameters"]))
        print(f"Statement: {rec['statement']}")
        print("Statement dependencies: " + (", ".join(rec["statement_dependencies"]) or "-"))
        print("Proof dependencies: " + (", ".join(rec["proof_dependencies"]) or "-"))
        if rec["unresolved_references"]:
            print("Unresolved: " + ", ".join(rec["unresolved_references"]))
        if ps:
            strat = ps.get("main_strategy")
            if ps.get("induction_variable"):
                strat += f" on {ps['induction_variable']}"
            print(f"Proof strategy: {strat} ({ps.get('mode')}, main tactic: {ps.get('main_tactic')})")
            if ps.get("branches"):
                print("Branches: " + ", ".join(map(str, ps["branches"])))
            if ps.get("intermediate_assertions"):
                print("Intermediate assertions: " + ", ".join(map(str, ps["intermediate_assertions"])))
            print("Tactics: " + ", ".join(ps.get("tactics", [])))
        if rec.get("proof_outline"):
            print("Outline:")
            for line in rec["proof_outline"]:
                print("  " + line)
        if rec["parse_status"] != "ok":
            print(f"WARNING: {rec['parse_error']}")
        print()
    return 0


def cmd_graph(args: argparse.Namespace) -> int:
    con = _connect(args.db)
    opt = graph.Options(role=args.role, level=args.level, focus=args.focus or [], depth=args.depth,
                        direction=args.direction, files=args.file or [], exclude=args.exclude or [],
                        examples=args.examples, isolated=args.isolated, reduce=not args.no_reduce, hub=args.hub,
                        clusters=not args.no_clusters, stagger=args.stagger, rankdir=args.rankdir, raw=args.raw)
    g = graph.build(graph.load(con, args.role), opt)
    if args.format == "json":
        data = graph.to_json(g).encode()
    elif args.format == "dot":
        data = graph.to_dot(g, opt).encode()
    else:
        data = graph.render(graph.to_dot(g, opt), args.format)
    if args.output:
        Path(args.output).write_bytes(data)
        print(f"[lean-pipeline] {len(g.nodes)} nodes, {len(g.edges)} edges -> {args.output}", file=sys.stderr)
    else:
        sys.stdout.buffer.write(data)
    if not g.nodes:
        print("[lean-pipeline] note: the graph is empty (try --isolated, --examples or another --level)",
              file=sys.stderr)
    return 0


def cmd_stats(args: argparse.Namespace) -> int:
    con = _connect(args.db)
    q = lambda sql: con.execute(sql).fetchall()  # noqa: E731
    print("Declarations by kind:")
    for k, n in q("SELECT kind, COUNT(*) FROM declarations GROUP BY kind ORDER BY 2 DESC"):
        print(f"  {k:16} {n}")
    print("Main proof strategies:")
    for k, n in q("SELECT main_strategy, COUNT(*) FROM declarations WHERE main_strategy IS NOT NULL "
                  "GROUP BY 1 ORDER BY 2 DESC"):
        print(f"  {k:16} {n}")
    print("Most used tactics:")
    for k, n in q("SELECT tactic, COUNT(*) FROM tactics WHERE tactic NOT LIKE 'term:%' "
                  "GROUP BY 1 ORDER BY 2 DESC LIMIT 15"):
        print(f"  {k:16} {n}")
    print("Reference origins:")
    for k, n in q("SELECT origin, COUNT(*) FROM refs GROUP BY 1 ORDER BY 2 DESC"):
        print(f"  {k:16} {n}")
    print("Warnings:")
    for k, n in q("SELECT kind, COUNT(*) FROM warnings GROUP BY 1"):
        print(f"  {k:16} {n}")
    return 0


def cmd_serve(args: argparse.Namespace) -> int:
    if not Path(args.db).exists():
        raise SystemExit(f"error: database {args.db} not found")
    from .web import serve
    serve(Path(args.db), args.host, args.port, args.verbose)
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="lean_pipeline", description="Syntactic extraction for Lean 4 repositories")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("extract", help="extract a repository into SQLite (and optionally JSONL)")
    p.add_argument("repo")
    p.add_argument("--db", help="output SQLite file (default: <repo-name>.sqlite)")
    p.add_argument("--jsonl", help="also write one JSON record per declaration")
    p.add_argument("--quiet", action="store_true", help="do not print individual warnings")
    p.add_argument("--rebuild", action="store_true", help="rebuild the Lean extractor first")
    p.add_argument("--no-progress", action="store_true",
                   help="never show a progress bar (shown only for large repositories when tqdm is installed)")
    p.set_defaults(fn=cmd_extract)

    p = sub.add_parser("show", help="show the record for a declaration")
    p.add_argument("db")
    p.add_argument("name")
    p.add_argument("--json", action="store_true")
    p.set_defaults(fn=cmd_show)

    p = sub.add_parser("graph", help="export the repository dependency graph",
                       description="Dependency graph between repository declarations. By default: anonymous "
                                   "declarations and isolated nodes hidden, transitive edges removed, "
                                   "widely used declarations collapsed to a 'used by N' badge, one cluster per file.")
    p.add_argument("db")
    p.add_argument("--format", choices=["dot", "json", "svg", "png", "pdf"], default="dot",
                   help="svg/png/pdf are rendered with Graphviz `dot`")
    p.add_argument("-o", "--output", help="write to this file instead of stdout")
    p.add_argument("--role", choices=["statement", "proof", "all"], default="all")
    p.add_argument("--level", choices=["decl", "file", "namespace"], default="decl",
                   help="aggregate declarations per file or namespace (overview of large repositories)")
    p.add_argument("--focus", action="append", metavar="NAME",
                   help="only the neighbourhood of this declaration (repeatable)")
    p.add_argument("--depth", type=int, default=2, help="--focus radius in edges (0 = unlimited; default 2)")
    p.add_argument("--direction", choices=["deps", "users", "both"], default="both",
                   help="--focus: follow what it uses, what uses it, or both")
    p.add_argument("--file", action="append", metavar="SUBSTR", help="keep declarations of matching files")
    p.add_argument("--exclude", action="append", metavar="SUBSTR", help="drop declarations of matching files")
    p.add_argument("--examples", action="store_true", help="include `example`s and unnamed instances")
    p.add_argument("--isolated", action="store_true", help="include declarations without edges")
    p.add_argument("--no-reduce", action="store_true", help="keep transitive edges")
    p.add_argument("--hub", type=int, default=12,
                   help="collapse incoming edges of declarations used by more than N others (0 = off)")
    p.add_argument("--no-clusters", action="store_true", help="do not group nodes by file")
    p.add_argument("--stagger", type=int, default=3, help="spread leaf fans over N ranks (1 = off)")
    p.add_argument("--rankdir", choices=["BT", "TB", "LR", "RL"], default="BT")
    p.add_argument("--raw", action="store_true", help="every edge, no filtering or layout help")
    p.set_defaults(fn=cmd_graph)

    p = sub.add_parser("stats", help="summary statistics")
    p.add_argument("db")
    p.set_defaults(fn=cmd_stats)

    p = sub.add_parser("serve", help="interactive web explorer for a database")
    p.add_argument("db")
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=8000)
    p.add_argument("--verbose", action="store_true", help="log requests and query times")
    p.set_defaults(fn=cmd_serve)

    args = ap.parse_args(argv)
    return args.fn(args)
