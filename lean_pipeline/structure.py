"""Proof-structure summaries computed from the syntactic step tree emitted by the extractor.

All classifications here are *syntactic*: they look at which tactics appear and how blocks
are nested, never at what the tactics would do.
"""

from __future__ import annotations

from typing import Callable, Iterator

INDUCTION = {"induction", "induction'", "induction_on", "strong_induction", "Nat.strong_induction_on",
             "Nat.le_induction", "Nat.rec", "Nat.recOn", "Nat.strongRecOn", "Finset.induction_on",
             "Nat.twoStepInduction"}
CASE_ANALYSIS = {"cases", "cases'", "rcases", "rcases'", "match", "by_cases", "split", "split_ifs",
                 "interval_cases", "fin_cases", "obtain", "rintro", "Or.elim", "Classical.byCases",
                 "if"}
CONTRADICTION = {"by_contra", "by_contra!", "by_contra'", "contrapose", "contrapose!", "exfalso",
                 "absurd", "Classical.byContradiction", "False.elim", "nomatch", "contradiction"}
CALC = {"calc"}
STRUCTURAL_CONTEXTS = {"alt", "match_alt", "case", "next", "bullet"}


def iter_steps(steps: list[dict], depth: int = 0) -> Iterator[tuple[dict, int]]:
    """Pre-order traversal over every step, including nested blocks."""
    for s in steps:
        yield s, depth
        for b in s.get("blocks", []):
            yield from iter_steps(b.get("steps", []), depth + 1)


def _strategy_name(tactic: str, step: dict) -> str | None:
    if tactic in INDUCTION:
        return "induction"
    if tactic in CASE_ANALYSIS:
        if tactic in ("obtain", "rintro", "rcases", "rcases'") and "|" not in step.get("text", ""):
            return None  # plain destructuring, not a case split
        return "case_analysis"
    if tactic in CONTRADICTION:
        return "contradiction"
    if tactic in CALC:
        return "calc"
    return None


def _step_key(step: dict) -> str:
    """Tactic name, or for term steps the head (``match``, ``calc``, the applied constant...)."""
    if step.get("tactic") == "term":
        return step.get("head") or "term"
    return step.get("tactic", "")


_PRIORITY = ["induction", "case_analysis", "contradiction", "calc"]


def summarize(proof: dict | None, resolve_ref: Callable[[str], dict | None]) -> dict | None:
    """Build the ``proof_structure`` record.

    ``resolve_ref`` maps a raw identifier to ``{"name", "origin"}`` or ``None`` for locals.
    """
    if proof is None:
        return None
    steps = proof.get("steps", [])
    mode = proof.get("mode")
    all_steps = list(iter_steps(steps))

    # tactic counts, in order of first appearance
    counts: dict[str, int] = {}
    for s, _ in all_steps:
        t = s.get("tactic")
        if t and t != "term":
            counts[t] = counts.get(t, 0) + 1

    # main strategy: highest-priority structural tactic at the top level
    top = steps
    candidates: list[tuple[dict, str, str]] = []  # (step, strategy, tactic)
    if steps and (mode == "equations" or (mode == "term" and len(steps) == 1 and steps[0].get("head") == "match")):
        candidates = [(steps[0], "case_analysis", "match")]
    else:
        for s in top:
            key = _step_key(s)
            if name := _strategy_name(key, s):
                candidates.append((s, name, key))
    strategy_step = main_strategy = main_tactic = None
    if candidates:
        strategy_step, main_strategy, main_tactic = min(candidates, key=lambda c: _PRIORITY.index(c[1]))
    else:
        if mode == "tactic":
            closing = [s for s in top if s.get("tactic") not in ("intro", "intros", "rintro")]
            if len(top) == 1 or (closing and len(closing) == 1):
                main_strategy = "direct"
                main_tactic = (closing or top)[0].get("tactic")
            elif any(s.get("assertions") for s, _ in all_steps):
                main_strategy = "forward_reasoning"
            else:
                main_strategy = "tactic_sequence"
        elif mode in ("term", "equations", "structure_instance"):
            main_strategy = "term"
            main_tactic = steps[0].get("head") if steps else None

    # branches of the main strategy
    branches: list[dict] = []
    if strategy_step is not None:
        for b in strategy_step.get("blocks", []):
            if b.get("context") in ("alt", "match_alt"):
                branches.append({"label": b.get("label"), "vars": b.get("vars", []), "line": b.get("line")})
        if not branches and strategy_step in top:
            # goals produced by the strategy tactic, handled by following bullets / `case` / `next`
            idx = top.index(strategy_step)
            n = 0
            for s in top[idx + 1:]:
                if s.get("tactic") in ("·", "case", "next"):
                    for b in s.get("blocks", []):
                        n += 1
                        label = b.get("label")
                        if not label:
                            if main_tactic == "by_cases":
                                label = "pos" if n == 1 else "neg" if n == 2 else f"goal {n}"
                            else:
                                label = f"goal {n}"
                        branches.append({"label": label, "vars": b.get("vars", []), "line": b.get("line")})
                elif n:
                    break

    induction_variable = None
    induction_hypotheses: list[str] = []
    if main_strategy == "induction" and strategy_step is not None:
        tg = strategy_step.get("targets", [])
        induction_variable = tg[0] if len(tg) == 1 else (tg or None)
        for b in branches:
            induction_hypotheses += [v for v in b.get("vars", []) if v not in induction_hypotheses]
        if not induction_hypotheses:  # `induction' n with m ih` names them on the tactic itself
            induction_hypotheses = list(strategy_step.get("introduces", []))
    case_targets = strategy_step.get("targets", []) if (strategy_step and main_strategy == "case_analysis") else []

    # intermediate assertions
    assertions = [a for s, _ in all_steps for a in s.get("assertions", [])]
    assertion_names = [a.get("name") or a.get("type") for a in assertions
                       if a.get("kind") in ("have", "let", "suffices", "obtain", "set", "haveI", "letI",
                                            "have'", "replace", "show")]

    # explicit applications of lemmas/theorems, per step
    applications = []
    for s, depth in all_steps:
        for raw in s.get("refs", []):
            r = resolve_ref(raw)
            if r is None:
                continue
            applications.append({"tactic": _step_key(s), "name": r["name"], "origin": r["origin"],
                                 "line": s.get("line"), "depth": depth})

    nested: dict[str, int] = {}
    max_depth = 0
    for s, depth in all_steps:
        max_depth = max(max_depth, depth)
        for b in s.get("blocks", []):
            c = b.get("context", "?")
            nested[c] = nested.get(c, 0) + 1

    return {
        "mode": mode,
        "main_strategy": main_strategy,
        "main_tactic": main_tactic,
        "induction_variable": induction_variable,
        "induction_hypotheses": induction_hypotheses,
        "case_targets": case_targets,
        "branches": [b["label"] for b in branches],
        "branch_details": branches,
        "intermediate_assertions": assertion_names,
        "assertion_details": assertions,
        "tactics": list(counts),
        "tactic_counts": counts,
        "applications": applications,
        "nested_blocks": nested,
        "max_depth": max_depth,
        "steps": steps,
    }


def outline(proof: dict | None, resolve_ref: Callable[[str], dict | None]) -> list[str]:
    """Indented human-readable outline (purely syntactic)."""
    if not proof:
        return []
    lines: list[str] = []

    def describe(s: dict) -> str:
        t = _step_key(s)
        refs = []
        for raw in s.get("refs", []):
            r = resolve_ref(raw)
            if r is not None:
                refs.append(r["name"])
        parts = [t]
        if s.get("targets"):
            parts.append("on " + ", ".join(s["targets"]))
        for a in s.get("assertions", []):
            nm = a.get("name") or ""
            ty = f" : {a['type']}" if a.get("type") else ""
            parts.append(f"[{a.get('kind')} {nm}{ty}]".replace("  ", " "))
        if s.get("introduces") and t in ("intro", "intros", "rintro", "fun", "obtain", "rcases", "induction'",
                                         "cases'", "by_contra", "by_cases", "choose", "set"):
            parts.append("introduces " + ", ".join(s["introduces"]))
        if refs:
            parts.append("uses " + ", ".join(dict.fromkeys(refs)))
        return " ".join(parts)

    def go(steps: list[dict], indent: int) -> None:
        for s in steps:
            lines.append("  " * indent + "- " + describe(s))
            for b in s.get("blocks", []):
                ctx = b.get("context")
                label = b.get("label")
                vars_ = b.get("vars") or []
                head = {"alt": "case", "match_alt": "case", "case": "case", "next": "next",
                        "bullet": "goal", "calc_step": "calc step"}.get(ctx, ctx)
                desc = f"{head} {label}" if label else head
                if vars_ and ctx in ("alt", "case", "next"):
                    desc += " (introduces " + ", ".join(vars_) + ")"
                lines.append("  " * (indent + 1) + f"[{desc}]")
                go(b.get("steps", []), indent + 2)

    go(proof.get("steps", []), 0)
    return lines
