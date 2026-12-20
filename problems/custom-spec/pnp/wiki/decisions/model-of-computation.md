# Decision: Zipper-Tape Deterministic Turing Machine (`Core.Defs.DTM`)

- **Date:** 2026-12-20
- **Status:** Active (`[SPEC_DRAFT]`)

## Context
Formalizing `P` and `NP` in Lean 4 requires choosing a concrete model of polynomial-time computation. Mathlib provides `Turing.TM2ComputableInPolyTime`, which is stack-based and requires encoding typeclasses.

## Decision
We define a minimal, self-contained single-tape Deterministic Turing Machine (`Core.Defs.DTM`) over `List Bool` using a zipper tape `(left, head, right)` with absorbing `accept`/`reject` states and prefix-free pairing `encodePair`.

## Rationale
- **Auditability:** The entire computational model fits in ~110 lines of `src/Core/Defs.lean` with zero opaque dependencies.
- **Computability:** Concrete machines (`acceptAllDTM`, `rejectAllDTM`) evaluate directly via `#guard` and `decide` in `Tests/FiniteCases.lean`.
- **Future Equivalence:** Once `P ⊆ NP` and `3-SAT ∈ NP` are proved, we can add a bridge module proving equivalence with Mathlib's `Turing.TM2ComputableInPolyTime` without changing `Statements.lean`.
