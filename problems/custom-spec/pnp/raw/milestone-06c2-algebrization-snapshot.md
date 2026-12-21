# Milestone 6c-2 Audit Snapshot — Aaronson–Wigderson Algebrization Barrier

- **Date:** 2026-12-21
- **Commit:** `013c8a3` (`Prove Aaronson-Wigderson Algebrization barrier over canonical multilinear extension`)
- **Lean / Mathlib Version:** `v4.36.0` (pure core Lean 4 in `src/Obstructions/Algebrization.lean`, no Mathlib imports)
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (zero errors, zero warnings in `Obstructions.Algebrization` and `Tests.FiniteCases`)
- **Axioms (`Main.main_theorem_conditional`):** `[propext, Classical.choice, Quot.sound]`

## Modules Added / Updated
- `src/Obstructions/Algebrization.lean` (554 lines, new)
- `src/Obstructions/DeadEnds.lean` (imports `Obstructions.Algebrization`, documents all three verified classical barriers)
- `Tests/FiniteCases.lean` (5 new `#guard` tests for `eqTerm`, `mleEval` over `𝔽_5` Boolean & non-Boolean points, `decAlgQuery`/`encAlgQuery`, and `mleOracle`)

## Verified Definitions & Theorems (`Obstructions.Algebrization`)
- `embedBool`, `eqTerm`, `eqTerm_boolean`
- `eqProd`, `eqProd_boolean`
- `sumMod`, `mleEval`, `mleEval_boolean`, `mleEval_disjoint_or`
- `encAlgQuery`, `decAlgQuery`, `decAlgQuery_encAlgQuery`
- `mleOracle`, `mleOracle_bool`, `mleOracle_alg`
- `prefixFalseDTM`, `inPOracle_of_embed_false`, `inNPOracle_of_embed_false`
- `exists_alg_collapse : ∃ A : Oracle, ∀ L : DecisionLanguage, InNPOracle A L → InPOracle (mleOracle A) L`
- `exists_alg_separation : ∃ A : Oracle, ∃ L : DecisionLanguage, InNPOracle (mleOracle A) L ∧ ¬ InPOracle A L`
- `algebrization_barrier : (∃ A, ∀ L, InNPOracle A L → InPOracle (mleOracle A) L) ∧ (∃ A L, InNPOracle (mleOracle A) L ∧ ¬ InPOracle A L)`
