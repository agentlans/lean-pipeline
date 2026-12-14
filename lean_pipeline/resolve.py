"""Repository-wide name resolution.

Lean resolves an identifier ``x`` written inside ``namespace A.B`` with ``open C`` by trying
``A.B.x``, ``A.x``, ``x``, ``C.x`` (and ``A.B.C.x`` ...).  We reproduce that purely
syntactically against two tables:

* declarations found in the repository (only those in files the current file imports,
  transitively, or earlier in the same file), and
* constants of Lean core (dumped from the extractor's environment).

Every reference ends up with an explicit ``origin``:

``repo``        resolved to a declaration of this repository
``core``        resolved to a Lean core constant
``unresolved``  not found (typically a dependency such as Mathlib, which is not loaded,
                or an auto-bound variable); recorded as written, never guessed
"""

from __future__ import annotations

from dataclasses import dataclass, field


def _prefixes(ns: str) -> list[str]:
    """``A.B`` -> ``["A.B", "A", ""]``"""
    if not ns:
        return [""]
    parts = ns.split(".")
    return [".".join(parts[:i]) for i in range(len(parts), 0, -1)] + [""]


def _join(a: str, b: str) -> str:
    return f"{a}.{b}" if a else b


@dataclass
class DeclEntry:
    uid: str
    name: str
    file: str
    line: int


@dataclass
class Resolution:
    raw: str
    resolved: str | None
    origin: str            # repo | core | unresolved
    via_field: bool = False  # resolved a prefix; trailing components are field/dot notation
    ambiguous: bool = False
    uid: str | None = None   # repo only: uid of the declaration (parent type for constructors/fields)


@dataclass
class Resolver:
    core: set[str]
    repo: dict[str, list[DeclEntry]] = field(default_factory=dict)
    import_closure: dict[str, set[str]] = field(default_factory=dict)  # file -> files visible
    external_files: set[str] = field(default_factory=set)  # files importing modules outside repo/core

    namespaces: set[str] = field(default_factory=set)

    def __post_init__(self) -> None:
        for n in self.core:
            self._add_namespaces(n)

    def _add_namespaces(self, name: str) -> None:
        parts = name.split(".")
        for i in range(1, len(parts)):
            self.namespaces.add(".".join(parts[:i]))

    def add_repo_name(self, name: str, entry: DeclEntry) -> None:
        self.repo.setdefault(name, []).append(entry)
        self._add_namespaces(name)

    def _visible_repo(self, name: str, file: str, line: int) -> list[DeclEntry]:
        cands = self.repo.get(name)
        if not cands:
            return []
        visible = self.import_closure.get(file, set())
        return [c for c in cands if (c.line <= line if c.file == file else c.file in visible)]

    def _candidates(self, name: str, ns: str, opens: list[str]) -> list[str]:
        if name.startswith("_root_."):
            return [name[len("_root_."):]]
        prefixes = _prefixes(ns)
        cands = [_join(p, name) for p in prefixes]
        cands += [_join(_join(p, o), name) for o in opens for p in prefixes]
        return list(dict.fromkeys(cands))

    def _lookup(self, name: str, ns: str, opens: list[str], file: str, line: int) -> Resolution | None:
        n_ns = len(_prefixes(ns)) - 1  # candidates before this index come from enclosing namespaces
        for i, cand in enumerate(self._candidates(name, ns, opens)):
            hits = self._visible_repo(cand, file, line)
            # A match through `open` (or at the root) competes with same-named constants in
            # dependencies we cannot see (e.g. Mathlib); flag it instead of claiming certainty.
            uncertain = i >= n_ns and file in self.external_files
            if hits:
                # several same-named declarations visible: the latest one in this file wins,
                # otherwise the first imported one (the reference is flagged ambiguous anyway)
                here = [h for h in hits if h.file == file]
                best = max(here, key=lambda h: h.line) if here else hits[0]
                return Resolution(name, cand, "repo", ambiguous=len({h.uid for h in hits}) > 1 or
                                  (uncertain and i > n_ns), uid=best.uid)
            if cand in self.core:
                return Resolution(name, cand, "core", ambiguous=uncertain and i > n_ns)
        return None

    def resolve(self, name: str, ns: str, opens: list[str], file: str, line: int) -> Resolution:
        res = self._lookup(name, ns, opens, file, line)
        if res:
            return res
        # `foo.bar.baz` where `foo.bar` is a constant and `.baz` is field/dot notation
        parts = name.split(".")
        for i in range(len(parts) - 1, 0, -1):
            res = self._lookup(".".join(parts[:i]), ns, opens, file, line)
            # `Nat.factorial` with `Nat` known: `Nat` is a namespace, so this is an unknown
            # constant inside it (e.g. from Mathlib), not field notation on `Nat`.
            if res and res.resolved not in self.namespaces:
                res.raw = name
                res.via_field = True
                return res
        return Resolution(name, None, "unresolved")
