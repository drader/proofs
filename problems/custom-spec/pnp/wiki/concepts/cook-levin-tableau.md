---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Ground.CookLevinTableau
tags:
  - cook-levin
  - np-completeness
  - 3sat
  - tableau
---

# Cook–Levin Computation Tableau (`Theory.Ground.CookLevinTableau`)

Kernel-verified combinatorial core of the Cook–Levin theorem, encoding polynomial-time `Core.Defs.DTM` verifier executions into `3-SAT` via Tseitin clause splitting from [[boolean-satisfiability-and-3sat]].

## Shifted Tape-Index Semantics

To decouple tableau logic from zipper-list surgery, `CookLevinTableau` introduces absolute column indexing over `tblWidth S = 2 * S + 1` columns (centered at initial head column `S`):

- `zipperCell t h j` returns the symbol at column `j` when the head sits at column `h`.
- `zipperCell_moveTape` proves in one clean lemma that `moveTape t w m` updates only column `h` to `w` and preserves every `j ≠ h` (whenever `m = .left → 0 < h`).
- `runWithPos V cfg0 S t` pairs `runDTM V t cfg0` (`runWithPos_fst`) with the tracked head column `h ∈ [S - t, S + t]` (`runWithPos_bounds`).

## Tableau CNF & 3-CNF Construction

For a verifier `V : DTM`, step budget `S ≥ 2 * x.length + 2 + P`, witness budget `P`, and input `x`, `tableauCNF V S P x` combines five clause families over `tblStride S V.numStates = 4 * (2 * S + 1) + V.numStates` variables per time slice:

1. `initClauses`: fixes `t = 0` start state, head at `S`, prefix `pairPrefix x`, blank boundaries, and witness-region cells with exact-one-symbol and blank-monotonicity constraints (`w.length ≤ P`).
2. `headUniqueClauses`: at-most-one head column per step `t < S`.
3. `frameClauses`: non-head tape cells persist unchanged from `t` to `t + 1`.
4. `transClauses`: 4-literal clauses enforcing `effTrans V q s` for state, written symbol, and next head position at interior columns `0 < j < 2 * S`.
5. `acceptClauses`: requires `V.accept` at step `S` and excludes every other state at step `S`.

Applying `to3CNF` yields `tableau3CNF V S P x` with `Is3CNF` (`tableau3CNF_is3CNF`).

## Verified Theorems

- `tableau3CNF_equisat`: for `2 * x.length + 2 + P ≤ S`, `Satisfiable (tableau3CNF V S P x) ↔ ∃ w, w.length ≤ P ∧ acceptsIn V S (encodePair x w) = true`.
- `cook_levin_semantic`: for every `L` with `InNP L`, there exist `V : DTM` and polynomial bounds `S, P` such that `∀ x, L x ↔ ThreeSATLang (encodeCNF (tableau3CNF V (S x.length) (P x.length) x))`.

## Relations

- Pairs with [[three-sat-in-np]] and [[karp-reductions-and-np-completeness]].
- Uses `to3CNF_equisat` and `encodeCNF_injective` from [[boolean-satisfiability-and-3sat]].
- Open engineering follow-up (Milestone 5b): construct an explicit polynomial-time `DTM` emitter (`PolyComputable`) for `x ↦ encodeCNF (tableau3CNF V (S x.length) (P x.length) x)` to upgrade `cook_levin_semantic` to syntactic `NPComplete ThreeSATLang`.
- Tracked in [[state]] and cataloged in [[index]].
