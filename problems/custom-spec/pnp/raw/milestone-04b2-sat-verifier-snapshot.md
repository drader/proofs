# Milestone 4b-2 Audit Snapshot — `3-SAT ∈ NP` (`SATVerifier`)

- **Date:** 2026-12-20
- **Commit:** `8984120` (`Prove 3-SAT ∈ NP via explicit 8-symbol SymDTM verifier`)
- **Lean / Mathlib Version:** `v4.36.0`
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:**
  - Static escape-hatch scan (`src/` excluding `Obstructions`): `[PASS]`
  - Build: `Build completed successfully` (all targets including `Theory.Ground.SATVerifier`, `Tests.FiniteCases`, `Audit.Check`)
  - Axiom audit: `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Verified Modules & Key Declarations
- `src/Theory/Ground/SATVerifier.lean` (`Theory.Ground.SATVerifier`):
  - `VState`, `vNumStates` (`126` states), `vToNat`, `vFromNat`, `vFromNat_vToNat`, `vToFin`, `vToFin_inj`
  - `vTrans`, `satVerifier : SymDTM`
  - Phase 0 separator conversion & rewind (`run_p0_scan`, `run_p0_rewind_nil`)
  - Unary variable index shuttle & witness marking/unmarking (`run_eval_nat_one_bit`, `run_eval_nat_zero_bit`, `run_eval_nat`, `run_skip_nat`)
  - Clause & CNF verification (`run_clause_tag`, `run_cnf_tag`)
  - Quadratic time bound (`satVerifierTime`, `satVerifierTime_poly : PolyBound satVerifierTime`)
  - Soundness, completeness & halting (`satVerifier_correct`)
  - Main theorem: **`threeSAT_inNP : InNP ThreeSATLang`** (transferred to 3-symbol `Core.Defs.DTM` via `symDTM_inNP`)
- `Tests/FiniteCases.lean`:
  - 4 `#guard` tests confirming `satVerifier` accepts a satisfiable 3-CNF with a valid witness, rejects it with a falsifying witness, rejects an unsatisfiable 3-CNF, and rejects malformed inputs.
