---
type: concept
problem: pnp
status: verified
lean_modules:
  - Core.Defs
  - Statements
  - Theory.Ground.Basic
  - Obstructions.Sharpness
tags:
  - complexity
  - turing-machine
  - p-vs-np
  - ground-theory
---

# Deterministic Turing Machines & Complexity Classes (`P`, `NP`)

This page compiles the verified computational foundation in `src/Core/Defs.lean`, `src/Statements.lean`, and `src/Theory/Ground/Basic.lean`.

## Machine Model
- **Tape Representation:** Two-sided zipper tape (`Tape`) over `TapeSymbol` (`blank`, `zero`, `one`, `mark`) with total `stepConfig` and fuel-indexed `runDTM`. See [[model-of-computation]] for the rationale behind this representation.
- **Polynomial Bounds:** `PolyBound T` asserts `∃ c d : Nat, ∀ n, T n ≤ c * (n ^ d + 1)`.
- **Pairing:** `encodePair x w` embeds two bitstrings prefix-freely by doubling each bit of `x`, appending `[false, true]`, and concatenating `w`.

## Complexity Classes & Main Statement
- **`InP L`:** There exists a `DTM` `M` and `PolyBound T` such that `M` decides `L` within `T x.length` steps.
- **`InNP L`:** There exists a verifier `DTM` `V`, a polynomial witness length bound `pw`, and a polynomial time bound `T` such that `L x ↔ ∃ w, w.length ≤ pw x.length ∧ acceptsIn V (T (encodePair x w).length) (encodePair x w)`.
- **`PEqualsNP` / `PNeqNP`:** Formalized in `Statements.lean` as `∀ L, InNP L → InP L` and its negation.

## Verified Baselines & Sharpness
- Trivial languages: `univLang_inP`, `emptyLang_inP`, `univLang_inNP`.
- Sharpness obstruction: `Obstructions.Sharpness.zero_step_ignores_input` shows that a zero-step machine cannot distinguish inputs, confirming time bounds are non-vacuous.

## Connections
- Feeds directly into [[p-subset-np]] and [[karp-reductions-and-np-completeness]].
- Referenced by [[cook-2000-clay]], [[state]], and root [[computational-complexity]].
