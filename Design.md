# Minimal Extraction Pipeline for Large Lean 4 Repositories

## Objective

Extract the essential mathematical structure of a Lean 4 repository directly from its source files, without rebuilding the repository, elaborating proofs, or using LLMs.

The pipeline focuses on three types of information:

1. Theorem statements and assumptions.
2. Logical dependencies.
3. Proof structure.

## 1. Extract Theorem Statements and Assumptions

For every theorem, lemma, and definition, extract:

- Fully qualified declaration name.
- Declaration type (theorem, lemma, definition).
- Mathematical statement (type).
- Explicit parameters and assumptions.
- Source file and line numbers.

Example:

    theorem add_comm (n m : Nat) :
        n + m = m + n := by
      ...

Extracted information:

    Name: Nat.add_comm
    Type: Theorem
    Parameters: n m : Nat
    Statement: n + m = m + n
    File: Nat/Basic.lean

Preserve the original statement rather than attempting to translate it into natural language.

## 2. Extract Logical Dependencies

Identify references to other declarations in theorem statements and proof bodies.

Maintain two distinct dependency lists:

- **Statement dependencies:** Definitions and declarations appearing in the theorem's type.
- **Proof dependencies:** Lemmas, theorems, and definitions referenced in the proof.

Example:

    theorem example (n : Nat) : P n := by
      apply lemma_A
      exact lemma_B n

Extracted information:

    Theorem: example

    Statement dependencies:
      - P

    Proof dependencies:
      - lemma_A
      - lemma_B

These relationships can subsequently be represented as a directed dependency graph.

## 3. Extract Proof Structure

Analyze proof syntax without executing tactics or checking proof validity.

Extract:

- Main tactics: induction, cases, apply, rw, simp, etc.
- Proof branches and case distinctions.
- Intermediate assertions: have, let, suffices.
- Explicit applications of lemmas and theorems.
- Nested proof blocks.
- Induction variables and hypotheses.

Example:

    theorem example (n : Nat) : P n := by
      induction n with
      | zero =>
          exact base_case
      | succ n ih =>
          have h := lemma_A ih
          exact lemma_B h

Extracted structure:

    Proof strategy: Induction on n

    Base case:
      - Apply base_case

    Inductive case:
      - Introduce induction hypothesis ih
      - Establish intermediate assertion h
      - Reference lemma_A
      - Complete using lemma_B

This is a syntactic representation of the proof, not a reconstruction of its complete logical semantics.

## 4. Unified Extraction Record

Store the extracted information in a simple, consistent format.

Example:

    {
      "name": "example",
      "kind": "theorem",
      "file": "Example.lean",
      "location": "10-18",
      "statement": "P n",
      "parameters": ["n : Nat"],
      "statement_dependencies": ["P"],
      "proof_dependencies": [
        "base_case",
        "lemma_A",
        "lemma_B"
      ],
      "proof_structure": {
        "main_strategy": "induction",
        "induction_variable": "n",
        "branches": ["zero", "successor"],
        "intermediate_assertions": ["h"],
        "tactics": [
          "induction",
          "have",
          "exact"
        ]
      }
    }

## 5. Implementation

Use a small set of tools:

| Component | Responsibility |
|---|---|
| Lean 4 parser | Parse source files |
| Syntax-tree traversal | Extract declarations and proof structures |
| Name/reference resolver | Identify referenced declarations |
| Python | Process and organize extracted data |
| SQLite | Store and query repository-wide results |

Prefer Lean's native parsing infrastructure because Lean supports extensible syntax and macros. Regular expressions alone are insufficient for reliable extraction.

No repository-wide compilation or proof elaboration is required. Unresolved references and syntax that cannot be interpreted should be recorded explicitly rather than guessed.

## 6. Final Scope

The entire project consists of three extraction tasks:

### A. Theorem Information

Names, statements, assumptions, and source locations.

### B. Dependency Information

References between definitions, lemmas, and theorems.

### C. Proof Structure

Tactics, branches, intermediate assertions, and proof organization.

### Explicitly Excluded

- LLM-based interpretation or summarization.
- Repository rebuilding.
- Proof elaboration and kernel verification.
- Mathematical novelty detection.
- Automated correctness assessment.
- Natural-language reconstruction of mathematical arguments.

## Guiding Principle

Extract only information explicitly available in Lean source syntax, preserve its structure and provenance, and avoid making semantic claims that require elaboration or mathematical interpretation.

The result is a lightweight, searchable mathematical dataset that captures the essential structure of a large Lean 4 repository.
