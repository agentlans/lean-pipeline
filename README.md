# Lean 4 Extraction Pipeline

This tool extracts theorem statements, dependencies, and proof structures from a Lean 4 repository. It uses only source syntax, as specified in [Design.md](Design.md). The tool does not build the target repository, load Mathlib, elaborate proofs, or use LLMs.

## Quick Start

### System Requirements

* Install `elan`. The file `extractor/lean-toolchain` pins `leanprover/lean4:v4.36.0`.
* The extractor parses with the Lean core it was built with. If the target repository uses a different Lean version, write that version into `extractor/lean-toolchain` and run the pipeline again, which rebuilds the extractor. The extractor builds and passes the tests with `v4.28.0` through `v4.37.0-rc2`.
* Install Python 3.11 or later. The tool uses only the Python standard library.

### Run the Pipeline

The first command builds `lean-extract` with `lake build`. This build uses only Lean core and finishes in a few seconds.

```bash
# Extract data from a repository into SQLite and JSONL
python3 -m lean_pipeline extract TestRepos/mathematics_in_lean --db out/mil.sqlite --jsonl out/mil.jsonl

# Show one record in human-readable text or JSON
python3 -m lean_pipeline show out/mil.sqlite C05S03.primes_infinite
python3 -m lean_pipeline show out/mil.sqlite C05S03.primes_infinite --json

# Generate dependency graphs
python3 -m lean_pipeline graph out/mil.sqlite --format svg -o deps.svg
python3 -m lean_pipeline graph out/mil.sqlite --focus MyNat --format svg -o mynat.svg

# Show database statistics
python3 -m lean_pipeline stats out/mil.sqlite

# Run unit tests
python3 -m unittest discover tests

```

## Architecture and Data Flow

The pipeline runs in five sequential stages:

1. **Parse source files:** Lean parses each file with `Parser.parseCommand` in an environment that contains Lean core and `Compat.lean`. Error recovery stays active. `Compat.lean` maps common Mathlib syntax (`lemma`, `ℝ`, `∑ x ∈ s, f`, `‖x‖`, `Type*`) to valid syntax nodes. Unknown tactics (`linarith [h]`, `field_simp at h ⊢`) parse as generic *name + arguments* nodes.
2. **Run repository syntax extensions:** The tool executes `notation`, `infix`, `syntax`, `macro`, `notation3`, and `scoped[NS]` commands, together with their surrounding `namespace`, `section`, `open`, and `set_option` commands. It also creates the notation that known attributes would register (cslib's `@[reduction_sys]` and `@[lts]`). When the body of a `macro` or `elab` fails to elaborate, the tool still loads its syntax. Proofs and definitions are never elaborated.
   Files are processed in import order, and each file sees the syntax of its imports as it would in Lean:
   * A file starts from the cached parser state of the import with the largest import closure.
   * The parser entries (tokens, parsers, categories, scoped entries) of its other imports are added directly, without re-elaborating them. Only `syntax foo := …` abbreviations are re-elaborated, because importers refer to the constant they declare.
   * `local` notation, root-level `open`s, and unclosed namespaces do not leak into importers.
   * A cached parser state is dropped after its last importer has been processed.
3. **Traverse syntax trees:** For each declaration, `lean-extract` records:
* Declaration kind and namespace-qualified name
* Binders and unmodified source statement text
* Identifiers in the statement and body
* Locally bound names (`fun`, `∀`, `intro`, `obtain ⟨x, hx⟩`, `induction … with | succ n ih`, `have h`)
* Nested proof-step trees (`by`, bullets, `case`, induction/match branches, `calc` steps, `<;>`)


4. **Resolve names:** The Python resolver matches identifiers against declarations in imported files and Lean core. Lookup searches enclosing namespaces first, then `open`ed namespaces.
5. **Write output:** The pipeline writes records to an SQLite database (`declarations`, `parameters`, `refs`, `tactics`, `assertions`, `branches`, `aux_names`, `warnings`, and the `dependency_edges` view) and an optional JSONL file.

## Output Schema Reference

### Reference Origins (`refs` / `references`)

Each reference row includes an explicit `origin` value:

| `origin` | Description |
| --- | --- |
| `repo` | Declaration, constructor, or field in this repository. `refs.target_uid` points to the declaration UID (or the parent type UID for constructors and fields). |
| `core` | Constant in Lean core. |
| `unresolved` | Identifier not found in the repository or Lean core (usually from Mathlib or another unloaded dependency). |
| `auto_bound` | Unbound single-letter identifier in a declaration header when `autoImplicit` is enabled. |
| `self` | Recursive self-reference. The tool excludes these from dependency lists. |

Two boolean flags provide extra resolution data:

* `ambiguous = 1`: The resolver matched the name through an `open` command in a file that has external dependencies. An external constant with the same name can override it.
* `via_field = 1`: The expression `c.foo` resolved to constant `c`, and `.foo` represents field or dot notation.

### Warning Types (`warnings`)

Errors do not stop extraction. The tool prints warnings (unless you pass `--quiet`) and writes them to the `warnings` table:

* **`parse_error`:** The parser rejected a text span, usually because Mathlib syntax is missing from `Compat.lean` or a macro failed to load. The declaration gets `parse_status: "partial"`, and parsing continues at the next command.
* **`syntax_extension`:** A repository `notation`, `macro`, or `elab` command failed to run because it requires built dependencies (such as Mathlib meta code). Later uses of that syntax can cause `parse_error` warnings.
* **`file_error`:** The tool could not read or process a file.

## Dependency Graph Options

By default, the `graph` subcommand generates a simplified view instead of all raw edges:

* **Roll up members:** References to constructors and fields (`MyNat.succ`, `Point.x`) count as references to their parent type.
* **Hide noise:** The graph hides `example` declarations, unnamed instances, and isolated nodes (`--examples`, `--isolated`).
* **Remove transitive edges:** If `a → b → c` exists, the graph hides `a → c` (`--no-reduce`).
* **Group hubs:** Declarations used by more than 12 others show a `"used by N"` badge instead of incoming edges (`--hub N`; set `0` to disable).
* **Format layout:** Files form clusters, leaf fans span multiple ranks, and disconnected components stack vertically. Node color and shape indicate declaration kind (shown in the legend). Dashed edges show statement references, solid edges show proof references, and red nodes mark partially parsed declarations. SVG tooltips display statements and source locations.

| Option | Function |
| --- | --- |
| `--focus NAME [--depth N] [--direction deps|users|both]` | Show the local neighborhood around a declaration (repeatable). |
| `--level file|namespace` | Group nodes by file or namespace and label edges with reference counts. |
| `--file SUBSTR` / `--exclude SUBSTR` | Include or exclude files whose path contains `SUBSTR` (for example, `--exclude solutions`). |
| `--format dot|json|svg|png|pdf`, `-o FILE` | Set the output format and path (`svg`, `png`, and `pdf` require Graphviz `dot`). |
| `--rankdir BT|TB|LR|RL` | Set layout direction. Default is `BT` (foundations at the top). |
| `--raw` | Output every edge with no filtering or layout adjustments. |

On `mathematics_in_lean`, `--raw` produces a `126,000 × 390 pt` canvas. The default view reduces this to `3,200 × 3,600 pt` (or `2,250 × 2,600 pt` with `--exclude solutions`).

## Repository Layout

| Path | Function |
| --- | --- |
| `extractor/` | Lean 4 binary `lean-extract`: parses files and emits per-file JSON. |
| `extractor/LeanExtract/Compat.lean` | Defines parser shims for Mathlib syntax and a fallback rule for unknown tactics. |
| `extractor/LeanExtract/Extract.lean` | Extracts declarations, binders, references, and proof-step trees. |
| `extractor/LeanExtract/Driver.lean` | Runs the command loop, tracks scopes, and replays syntax extensions across imports. |
| `lean_pipeline/cli.py` | Implements CLI commands (`extract`, `show`, `graph`, `stats`). |
| `lean_pipeline/runner.py` | Builds and runs `lean-extract`, and finds `.lean` files. |
| `lean_pipeline/resolve.py` | Resolves identifiers across the repository. |
| `lean_pipeline/structure.py` | Summarizes proof strategies, branches, assertions, and tactics. |
| `lean_pipeline/pipeline.py` | Builds unified records (`Design.md` §4). |
| `lean_pipeline/db.py` | Defines the SQLite database schema. |
| `lean_pipeline/graph.py` | Renders dependency graphs (DOT, JSON, SVG, PNG, PDF). |
| `tests/` | Contains fixture repositories and end-to-end tests. |

## Benchmarks and Test Repositories

Unit tests use only local files in `tests/fixtures/`. To reproduce the benchmark results below, clone the external test repositories into `TestRepos/` (git-ignored) at these exact commits:

```bash
git clone https://github.com/mrLSD/awesome-lean4 TestRepos/awesome-lean4
git -C TestRepos/awesome-lean4 checkout 050c09654683719085e66aab3fd136b360b72bcf

git clone https://github.com/leanprover-community/mathematics_in_lean TestRepos/mathematics_in_lean
git -C TestRepos/mathematics_in_lean checkout cff01285931648054c4fe6817baed0ccd45c0372

mkdir -p out

```

`cslib` and `mathlib4` are the `v4.36.0` release archives, unpacked into `cslib-4.36.0/` and `mathlib4-4.36.0/`. Neither is built.

| Repository | Files | Declarations | Warnings | Partially Parsed | Runtime |
| --- | --- | --- | --- | --- | --- |
| `awesome-lean4` | 6 | 28 | 0 | 0 | `0.6 s` |
| `mathematics_in_lean` | 89 | 1651 | 3 | 2 | `~2 s` |
| `cslib` (Lean `v4.36.0`) | 351 | 5631 | 1 | 0 | `6 s` |
| `mathlib4` (Lean `v4.36.0`) | 9322 | 272125 | 833 | 213 | `~140 s`, 3 GB peak |

The cslib warning is accurate: the body of its `create_lts` elaborator needs the unbuilt `LTS.mk`, so only its syntax is loaded. Most remaining Mathlib warnings are in meta code using syntax from unbuilt dependencies (Qq `~q(...)`/`=Q`, ProofWidgets `jsx%`, `Cli`) or hand-written Mathlib parsers.

The 3 warnings in `mathematics_in_lean` come from Mathlib permutation-cycle notation (`c[1, 2, 3]`). `Compat.lean` omits this rule because a `c[` token breaks standard `c[i]` indexing.

## Known Limitations

Because the pipeline uses only syntax without type elaboration:

* **Declaration-wide local scope:** The extractor detects local variables per declaration, not per lexical block. A name bound anywhere in a declaration counts as local everywhere in that declaration.
* **Unresolved term dot-notation:** Dot notation on terms (`h.trans`, `(f x).symm`) cannot resolve without types. The resolver drops terms attributed to local `h` or marks them with `via_field`.
* **No notation expansion:** The extractor does not map notation uses back to underlying constants (for example, `a ⊞ b` does not record `myop`).
* **Syntactic strategy labels:** Proof strategy classifications (`induction`, `case_analysis`, `contradiction`, `calc`, `direct`, `forward_reasoning`, `tactic_sequence`, `term`) reflect top-level tactics, not mathematical proof structure.
* **Notation from unbuilt dependencies:** Notation of a dependency that is not part of the repository (Mathlib for cslib, Batteries for Mathlib) is only known if `Compat.lean` provides it. Shims are global: they do not depend on which dependency modules a file imports.
* **Curated shim list:** `Compat.lean` covers a subset of Mathlib, Batteries, and Qq syntax. Add rules there when new `parse_error` warnings appear.
* **Parser version:** The parser is the Lean core of the extractor's toolchain, so build the extractor with the target repository's Lean version. An older core does not know newer syntax. For example, cslib (`v4.36.0`) extracted with `v4.28.0`–`v4.31.0` gives 5–7 `parse_error` warnings instead of 1, and 1 partially parsed declaration, on `@[deprecated … +typeChanged]` and `grind => …`. With `v4.35.0`–`v4.37.0-rc2`, the cslib output is identical to `v4.36.0`.

## License

MIT — see [LICENSE](LICENSE).

