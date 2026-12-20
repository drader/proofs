# Milestone 5a Audit Snapshot — Cook–Levin Computation Tableau (`CookLevinTableau`)

- **Date:** 2026-12-20
- **Commit:** `cef344e` (`Prove Cook-Levin tableau equisatisfiability and semantic 3-SAT reduction`)
- **Lean / Mathlib Version:** `v4.36.0`
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:**
  - Static escape-hatch scan (`src/` excluding `Obstructions`): `[PASS]`
  - Build: `Build completed successfully` (all targets including `Theory.Ground.CookLevinTableau`, `Tests.FiniteCases`, `Audit.Check`)
  - Axiom audit: `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Verified Modules & Key Declarations
- `src/Theory/Ground/CookLevinTableau.lean` (`Theory.Ground.CookLevinTableau`):
  - Indexed tape semantics: `symIdx`, `allSyms`, `effTrans`, `stepConfig_eq_effTrans`, `zipperCell`, `movePos`, `zipperCell_moveTape`, `runWithPos`, `runWithPos_fst`, `runWithPos_bounds`, `zipperCell_initTape`, `pairPrefix`, `pairPrefix_length`
  - Tableau variable indexing & canonical assignment: `tblWidth`, `tblStride`, `cellVar`, `headVar`, `stateVar`, `tableauAssign`, `tableauAssign_cellVar`, `tableauAssign_headVar`, `tableauAssign_stateVar`
  - Tableau CNF & 3-CNF: `witnessCellClauses`, `initClauses`, `headUniqueClauses`, `frameClauses`, `transClauses`, `acceptClauses`, `tableauCNF`, `tableau3CNF`, `tableau3CNF_is3CNF`
  - Forward & backward soundness/completeness: `tableauCNF_satisfiable_of_accepts`, `extractWitnessAux`, `extractWitnessAux_length_le`, `accepts_of_tableauCNF_satisfiable`
  - Main theorems: **`tableau3CNF_equisat`** and **`cook_levin_semantic`**
- `Tests/FiniteCases.lean`:
  - 2 `#guard` tests confirming `tableauCNF` evaluates to `true` under `tableauAssign` for `acceptAllDTM` and that every clause of `tableau3CNF` has length `≤ 3`.
