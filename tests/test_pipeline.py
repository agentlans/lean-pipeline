"""End-to-end tests on tests/fixtures (run: python3 -m unittest discover tests)."""

from __future__ import annotations

import json
import shutil
import sqlite3
import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_pipeline import graph, runner
from lean_pipeline.db import write_db
from lean_pipeline.pipeline import build_records, is_strict_auto_bound_name

FIXTURES = Path(__file__).resolve().parent / "fixtures"


class PipelineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        files = runner.find_lean_files(FIXTURES)
        cls.raw = list(runner.run_extractor(FIXTURES, files))
        cls.ext = build_records(FIXTURES, cls.raw, runner.core_names())
        cls.by_uid = {r["uid"]: r for r in cls.ext.records}
        cls.tmp = tempfile.TemporaryDirectory()
        cls.db = Path(cls.tmp.name) / "fixture.sqlite"
        write_db(cls.db, cls.ext)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def rec(self, uid: str) -> dict:
        self.assertIn(uid, self.by_uid, f"missing declaration {uid}")
        return self.by_uid[uid]

    # --- A. theorem information ---------------------------------------------------------

    def test_theorem_information(self) -> None:
        r = self.rec("Sample.example_ind")
        self.assertEqual(r["kind"], "theorem")
        self.assertEqual(r["file"], "Sample/Basic.lean")
        self.assertEqual(r["location"], "20-26")
        self.assertEqual(r["statement"], "P n")
        self.assertEqual(r["parameters"], ["n : ℕ"])
        lemma = self.rec("Sample.lemma_A")
        self.assertEqual(lemma["kind"], "lemma")
        self.assertEqual(lemma["parameters"], ["{n : ℕ}", "ih : P n"])
        self.assertEqual(lemma["parameters_detail"][0]["binder"], "implicit")

    def test_variable_binders_are_context_variables(self) -> None:
        # `variable` binders of enclosing sections (layout of the `variable` node differs by Lean version)
        self.assertEqual(self.rec("useNotation")["context_variables"], ["(n : ℕ)"])
        self.assertIn("{α : Type*}", self.rec("Sample.example_ind")["context_variables"])

    def test_anonymous_declarations_get_location_uid(self) -> None:
        examples = [r for r in self.ext.records if r["kind"] == "example"]
        self.assertTrue(examples)
        for r in examples:
            self.assertIsNone(r["name"])
            self.assertRegex(r["uid"], r"^Sample/\w+\.lean:\d+$")

    def test_qualified_names_and_open_in(self) -> None:
        self.assertEqual(self.rec("Sample.with_open")["statement_dependencies"], ["Nat.succ"])
        self.assertIn("useNotation", self.by_uid)  # outside the namespace

    # --- B. dependencies -----------------------------------------------------------------

    def test_dependencies_match_design_example(self) -> None:
        r = self.rec("Sample.example_ind")
        self.assertEqual(r["statement_dependencies"], ["Sample.P"])
        self.assertEqual(r["proof_dependencies"], ["Sample.base_case", "Sample.lemma_A", "Sample.lemma_B"])

    def test_locals_are_not_dependencies(self) -> None:
        r = self.rec("Sample.uses_mathlib")
        deps = set(r["statement_dependencies"]) | set(r["proof_dependencies"])
        for local in ("a", "b", "hab", "h", "hx", "c", "hc", "d", "y", "z", "hz"):
            self.assertNotIn(local, deps)
        # Mathlib lemmas are unknown without building Mathlib: recorded, flagged unresolved
        self.assertIn("abs_sub_comm", r["unresolved_references"])
        self.assertIn("sq_nonneg", r["unresolved_references"])

    def test_cross_file_resolution_and_notation(self) -> None:
        r = self.rec("uses_op")
        self.assertEqual(r["parse_status"], "ok")
        self.assertEqual(r["statement"], "(a ⊞ 0) ⊞ 0 = a")
        self.assertEqual(r["proof_dependencies"], ["Sample.myop_zero"])

    def test_scoped_notation_with_partially_unknown_open(self) -> None:
        r = self.rec("Sample.uses_scoped_op")
        self.assertEqual(r["parse_status"], "ok")
        self.assertEqual(r["statement"], "a ⊠ 0 = a")

    def test_local_notation_does_not_leak_into_importers(self) -> None:
        r = self.rec("local_notation_does_not_leak")
        self.assertEqual(r["parse_status"], "ok", r.get("parse_error"))
        self.assertEqual(r["parameters"], ["ψ₀ : Nat"])

    def test_generic_tactic_stops_at_inline_alternative(self) -> None:
        r = self.rec("inline_alternatives")
        self.assertEqual(r["parse_status"], "ok", r.get("parse_error"))

    def test_set_image_builder_and_attribute_markers(self) -> None:
        r = self.rec("Sample.set_image_builder")
        self.assertEqual(r["parse_status"], "ok")
        self.assertEqual(r["statement"], "{n + 1 | n : Nat} = {m | ∃ n, n + 1 = m}")

    def test_replayed_notation_from_attributes_scoped_ns_and_notation3(self) -> None:
        # Sample/Replay.lean imports two modules, so the syntax of one of them is replayed
        for uid, stmt in [("Sample.Other.uses_attr_notation", "a ⭢βᶠ a"),
                          ("Sample.Other.uses_scoped_ns", "a† = a + 1"),
                          ("Sample.Other.uses_notation3", "∃₃ n : Nat, n = 0"),
                          ("Sample.Other.uses_scoped_notation3", "Γ₀(1, 2) = 3")]:
            r = self.rec(uid)
            self.assertEqual(r["parse_status"], "ok", r.get("parse_error"))
            self.assertEqual(r["statement"], stmt)

    def test_constructors_and_fields_resolve(self) -> None:
        names = {a["name"] for a in self.ext.aux_names}
        self.assertTrue({"Sample.Color.red", "Sample.Point.x", "Sample.Point.mk"} <= names)
        self.assertEqual(self.rec("Sample.Point")["statement_dependencies"], [])

    def test_recursion_is_not_a_dependency(self) -> None:
        r = self.rec("Sample.fib")
        self.assertNotIn("Sample.fib", r["proof_dependencies"])
        self.assertTrue(any(x["origin"] == "self" for x in r["references"]))

    # --- C. proof structure ----------------------------------------------------------------

    def test_induction_structure(self) -> None:
        ps = self.rec("Sample.example_ind")["proof_structure"]
        self.assertEqual(ps["main_strategy"], "induction")
        self.assertEqual(ps["induction_variable"], "n")
        self.assertEqual(ps["branches"], ["zero", "succ"])
        self.assertEqual(ps["induction_hypotheses"], ["n", "ih"])
        self.assertEqual(ps["intermediate_assertions"], ["h"])
        self.assertEqual(ps["tactics"], ["induction", "exact", "have"])

    def test_case_analysis_with_bullets(self) -> None:
        ps = self.rec("by_cases_example")["proof_structure"]
        self.assertEqual(ps["main_strategy"], "case_analysis")
        self.assertEqual(ps["main_tactic"], "by_cases")
        self.assertEqual(ps["branches"], ["pos", "neg"])

    def test_nested_blocks_and_assertions(self) -> None:
        r = self.rec("Sample/Basic.lean:42")
        ps = r["proof_structure"]
        kinds = [a["kind"] for a in ps["assertion_details"]]
        self.assertIn("suffices", kinds)
        self.assertIn("by", ps["nested_blocks"])          # `by decide` inside a term
        self.assertIn("calc_step", ps["nested_blocks"])
        self.assertGreaterEqual(ps["max_depth"], 1)

    def test_term_mode_and_equations(self) -> None:
        self.assertEqual(self.rec("Sample.match_term")["proof_structure"]["main_strategy"], "case_analysis")
        self.assertEqual(self.rec("Sample.fib")["proof_structure"]["mode"], "equations")
        self.assertEqual(self.rec("Sample.base_case")["proof_structure"]["mode"], "term")

    def test_mathlib_tactics_parse_generically(self) -> None:
        ps = self.rec("Sample.uses_mathlib")["proof_structure"]
        for t in ("linarith", "field_simp", "nlinarith", "norm_num", "use"):
            self.assertIn(t, ps["tactics"])
        self.assertEqual(self.rec("Sample.uses_mathlib")["parse_status"], "ok")

    # --- warnings instead of failures ------------------------------------------------------

    def test_unparsable_text_is_a_warning(self) -> None:
        r = self.rec("broken")
        self.assertEqual(r["parse_status"], "partial")
        self.assertIn("unexpected token", r["parse_error"])
        kinds = {(w["file"], w["kind"]) for w in self.ext.warnings}
        self.assertIn(("Sample/Basic.lean", "parse_error"), kinds)
        self.assertIn(("Sample/Notation.lean", "syntax_extension"), kinds)
        # extraction continued after the error
        self.assertIn("useNotation", self.by_uid)

    # --- storage -------------------------------------------------------------------------

    def test_sqlite(self) -> None:
        con = sqlite3.connect(self.db)
        n = con.execute("SELECT COUNT(*) FROM declarations").fetchone()[0]
        self.assertEqual(n, len(self.ext.records))
        edges = set(con.execute("SELECT source, target, role FROM dependency_edges").fetchall())
        self.assertIn(("Sample.example_ind", "Sample.lemma_A", "proof"), edges)
        self.assertIn(("Sample.example_ind", "Sample.P", "statement"), edges)
        rec = json.loads(con.execute("SELECT record FROM declarations WHERE uid='Sample.example_ind'").fetchone()[0])
        self.assertEqual(rec["proof_structure"]["main_strategy"], "induction")
        con.close()

    # --- graph views -----------------------------------------------------------------------

    def graph(self, **kw) -> graph.Graph:
        con = sqlite3.connect(self.db)
        try:
            return graph.build(graph.load(con), graph.Options(**kw))
        finally:
            con.close()

    def test_edges_target_uids_and_fold_constructors(self) -> None:
        con = sqlite3.connect(self.db)
        uids = {u for (u,) in con.execute("SELECT uid FROM declarations")}
        edges = con.execute("SELECT source, target FROM dependency_edges").fetchall()
        con.close()
        for s, t in edges:  # every edge ends at a declaration, never at a constructor/field
            self.assertIn(s, uids)
            self.assertIn(t, uids)

    def test_default_view_hides_examples_and_transitive_edges(self) -> None:
        g = self.graph()
        self.assertFalse([u for u, n in g.nodes.items() if not n.name])
        self.assertIn(("Sample.example_ind", "Sample.lemma_A"), g.edges)
        # example_ind -> P is implied by example_ind -> lemma_A -> P
        self.assertNotIn(("Sample.example_ind", "Sample.P"), g.edges)
        self.assertIn(("Sample.example_ind", "Sample.P"), self.graph(reduce=False).edges)

    def test_focus_and_hub(self) -> None:
        g = self.graph(focus=["lemma_A"], depth=1, direction="deps")
        self.assertEqual(set(g.nodes), {"Sample.lemma_A", "Sample.P"})
        self.assertTrue(g.nodes["Sample.lemma_A"].focus)
        g = self.graph(hub=2, reduce=False)
        self.assertEqual(g.nodes["Sample.P"].used_by, 4)
        self.assertFalse([e for e in g.edges if e[1] == "Sample.P"])

    def test_file_level(self) -> None:
        g = self.graph(level="file", examples=True)
        self.assertIn(("Sample/UsesNotation.lean", "Sample/Notation.lean"), g.edges)

    def test_web_api(self) -> None:
        import threading
        import urllib.request
        from http.server import ThreadingHTTPServer
        from lean_pipeline.web import Explorer, make_handler

        ex = Explorer(self.db)
        d = ex.decl({"uid": "Sample.lemma_A"})
        self.assertIn("Sample.P", [e["target"] for e in d["deps"] if e["origin"] == "repo"])
        self.assertEqual(ex.used_by_count("Sample.P"), ex.users({"uid": "Sample.P"})["total"])
        self.assertGreaterEqual(ex.used_by_count("Sample.P"), 4)
        g = ex.graph({"uid": "Sample.lemma_A", "depth": "1", "dir": "deps"})
        self.assertEqual({n["uid"] for n in g["nodes"]}, {"Sample.lemma_A", "Sample.P"})
        self.assertIn({"source": "Sample.lemma_A", "target": "Sample.P", "roles": ["statement"]}, g["edges"])
        self.assertTrue(any(x["uid"] == "Sample.lemma_A" for x in ex.search({"q": "lemma_A"})["declarations"]))
        fg = ex.file_graph({"path": "Sample/UsesNotation.lean", "depth": "1"})
        self.assertIn({"source": "Sample/UsesNotation.lean", "target": "Sample/Notation.lean", "roles": ["import"]},
                      fg["edges"])
        self.assertIn("Sample", [c["name"] for c in ex.namespace({"ns": ""})["children"]])
        # Over HTTP: page and JSON endpoint.
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(ex, False))
        threading.Thread(target=httpd.serve_forever, daemon=True).start()
        try:
            base = f"http://127.0.0.1:{httpd.server_address[1]}"
            self.assertIn(b"<html", urllib.request.urlopen(base + "/").read())
            r = json.load(urllib.request.urlopen(base + "/api/decl?uid=Sample.lemma_A"))
            self.assertEqual(r["decl"]["uid"], "Sample.lemma_A")
        finally:
            httpd.shutdown()
            httpd.server_close()

    def test_dot_output(self) -> None:
        opt = graph.Options(examples=True, isolated=True)
        src = graph.to_dot(self.graph(examples=True, isolated=True), opt)
        self.assertIn("cluster_", src)
        self.assertIn("__stack0", src)  # disconnected components are stacked, not laid out in a row
        if shutil.which("dot"):
            subprocess.run(["dot", "-Tsvg"], input=src.encode(), capture_output=True, check=True)


class UnitTest(unittest.TestCase):
    def test_transitive_reduction(self) -> None:
        e = {("a", "b"), ("b", "c"), ("a", "c"), ("c", "d"), ("a", "d"), ("x", "y"), ("y", "x"), ("x", "c")}
        self.assertEqual(graph.transitive_reduction(e),
                         {("a", "b"), ("b", "c"), ("c", "d"), ("x", "y"), ("y", "x"), ("x", "c")})

    def test_auto_bound_names(self) -> None:
        for ok in ("α", "x", "G", "x₁", "n'", "X12"):
            self.assertTrue(is_strict_auto_bound_name(ok), ok)
        for bad in ("Monoid", "xs", "Nat.succ", ""):
            self.assertFalse(is_strict_auto_bound_name(bad), bad)


if __name__ == "__main__":
    unittest.main()
