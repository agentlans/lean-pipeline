"""SQLite storage for extraction results."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

from .pipeline import RepoExtraction
from .structure import iter_steps

SCHEMA = """
CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT);

CREATE TABLE files (
    path TEXT PRIMARY KEY,
    module TEXT,
    imports TEXT,              -- JSON array
    n_declarations INTEGER,
    n_warnings INTEGER
);

CREATE TABLE declarations (
    id INTEGER PRIMARY KEY,
    uid TEXT UNIQUE,           -- name, or "file:line" for anonymous declarations (example, instance)
    name TEXT,
    kind TEXT,
    file TEXT REFERENCES files(path),
    start_line INTEGER,
    end_line INTEGER,
    namespace TEXT,
    statement TEXT,
    signature TEXT,
    doc TEXT,
    attributes TEXT,           -- JSON array
    parse_status TEXT,         -- ok | partial
    parse_error TEXT,
    proof_mode TEXT,           -- tactic | term | equations | NULL
    main_strategy TEXT,
    main_tactic TEXT,
    induction_variable TEXT,
    record TEXT,               -- full unified record (JSON)
    source TEXT
);
CREATE INDEX decl_name ON declarations(name);
CREATE INDEX decl_file ON declarations(file);
CREATE INDEX decl_kind ON declarations(kind);

CREATE TABLE parameters (
    decl_id INTEGER REFERENCES declarations(id),
    position INTEGER,
    binder TEXT,               -- explicit | implicit | strict_implicit | instance
    names TEXT,                -- space separated
    type TEXT,
    text TEXT
);
CREATE INDEX param_decl ON parameters(decl_id);

CREATE TABLE refs (
    decl_id INTEGER REFERENCES declarations(id),
    role TEXT,                 -- statement | proof
    raw_name TEXT,             -- as written in the source
    resolved_name TEXT,        -- fully qualified, or the raw name if unresolved
    origin TEXT,               -- repo | core | unresolved | self
    via_field INTEGER,         -- resolved a prefix; remainder is field/dot notation
    ambiguous INTEGER,
    line INTEGER,
    target_uid TEXT            -- origin = repo: uid of the target declaration (parent for constructors/fields)
);
CREATE INDEX refs_decl ON refs(decl_id);
CREATE INDEX refs_target ON refs(resolved_name);

CREATE TABLE tactics (
    decl_id INTEGER REFERENCES declarations(id),
    position INTEGER,          -- pre-order index within the proof
    tactic TEXT,
    depth INTEGER,             -- block nesting depth
    line INTEGER,
    text TEXT
);
CREATE INDEX tactics_decl ON tactics(decl_id);
CREATE INDEX tactics_name ON tactics(tactic);

CREATE TABLE assertions (
    decl_id INTEGER REFERENCES declarations(id),
    kind TEXT,                 -- have | let | suffices | show | obtain | set ...
    name TEXT,
    type TEXT,
    line INTEGER
);

CREATE TABLE branches (
    decl_id INTEGER REFERENCES declarations(id),
    position INTEGER,
    label TEXT,
    vars TEXT,                 -- space separated
    line INTEGER
);

CREATE TABLE aux_names (
    name TEXT,
    kind TEXT,                 -- constructor | field
    parent TEXT,
    file TEXT
);

CREATE TABLE warnings (
    file TEXT,
    line INTEGER,
    col INTEGER,
    kind TEXT,                 -- parse_error | syntax_extension | file_error
    message TEXT
);

-- Edges of the dependency graph between declarations of the repository (by uid; a use of a
-- constructor or field is an edge to its parent type).
CREATE VIEW dependency_edges AS
SELECT DISTINCT d.uid AS source, r.target_uid AS target, r.role AS role
FROM refs r JOIN declarations d ON d.id = r.decl_id
WHERE r.origin = 'repo' AND r.target_uid IS NOT NULL AND r.target_uid <> d.uid;
"""


def write_db(path: Path, ext: RepoExtraction) -> None:
    if path.exists():
        path.unlink()
    con = sqlite3.connect(path)
    try:
        con.executescript(SCHEMA)
        con.execute("INSERT INTO meta VALUES ('root', ?)", (ext.root,))
        con.executemany("INSERT INTO files VALUES (?,?,?,?,?)",
                        [(f["file"], f["module"], json.dumps(f["imports"]), f["declarations"], f["warnings"])
                         for f in ext.files])
        for rec in ext.records:
            ps = rec.get("proof_structure") or {}
            iv = ps.get("induction_variable")
            cur = con.execute(
                """INSERT INTO declarations (uid, name, kind, file, start_line, end_line, namespace, statement,
                   signature, doc, attributes, parse_status, parse_error, proof_mode, main_strategy, main_tactic,
                   induction_variable, record, source) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (rec["uid"], rec["name"], rec["kind"], rec["file"], rec["start_line"], rec["end_line"],
                 rec["namespace"], rec["statement"], rec["signature"], rec["doc"], json.dumps(rec["attributes"]),
                 rec["parse_status"], rec["parse_error"], ps.get("mode"), ps.get("main_strategy"),
                 ps.get("main_tactic"), json.dumps(iv) if isinstance(iv, list) else iv,
                 json.dumps({k: v for k, v in rec.items() if k != "source"}, ensure_ascii=False),
                 rec["source"]))
            did = cur.lastrowid
            con.executemany("INSERT INTO parameters VALUES (?,?,?,?,?,?)",
                            [(did, i, p.get("binder"), " ".join(p.get("names", [])), p.get("type"), p.get("text"))
                             for i, p in enumerate(rec["parameters_detail"])])
            con.executemany("INSERT INTO refs VALUES (?,?,?,?,?,?,?,?,?)",
                            [(did, r["role"], r["raw"], r["name"], r["origin"], int(r["via_field"]),
                              int(r["ambiguous"]), r["line"], r.get("target_uid")) for r in rec["references"]])
            tac_rows = []
            for i, (s, depth) in enumerate(iter_steps(rec.get("proof_tree") or [])):
                tac_rows.append((did, i, s.get("tactic") if s.get("tactic") != "term" else "term:" + str(s.get("head")),
                                 depth, s.get("line"), s.get("text")))
            con.executemany("INSERT INTO tactics VALUES (?,?,?,?,?,?)", tac_rows)
            con.executemany("INSERT INTO assertions VALUES (?,?,?,?,?)",
                            [(did, a.get("kind"), a.get("name"), a.get("type"), a.get("line"))
                             for a in ps.get("assertion_details", [])])
            con.executemany("INSERT INTO branches VALUES (?,?,?,?,?)",
                            [(did, i, b.get("label"), " ".join(b.get("vars", [])), b.get("line"))
                             for i, b in enumerate(ps.get("branch_details", []))])
        con.executemany("INSERT INTO aux_names VALUES (?,?,?,?)",
                        [(a["name"], a["kind"], a["parent"], a["file"]) for a in ext.aux_names])
        con.executemany("INSERT INTO warnings VALUES (?,?,?,?,?)",
                        [(w["file"], w.get("line"), w.get("col"), w.get("kind"), w.get("message"))
                         for w in ext.warnings])
        con.commit()
    finally:
        con.close()
