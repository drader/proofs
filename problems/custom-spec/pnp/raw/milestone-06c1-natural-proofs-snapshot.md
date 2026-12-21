# Milestone 6c-1 Audit Snapshot — Natural Proofs Barrier (Razborov–Rudich)

- **Date:** 2026-12-21
- **Commit:** `2689d93` (`Prove Razborov-Rudich Natural Proofs barrier over Boolean circuits`)
- **Lean / Mathlib Version:** `v4.36.0`
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (zero errors, zero warnings in `Obstructions.NaturalProofs`, zero `sorry`s, zero escape hatches)
- **Axioms (`Main.main_theorem_conditional`):** `[propext, Classical.choice, Quot.sound]`

## Modules & Verified Theorems

### `src/Obstructions/NaturalProofs.lean` (`Obstructions.NaturalProofs`)
- Exact finite bitstring & truth-table counting: `allInputs`, `allInputs_length`, `allInputs_mem_length`, `mem_allInputs_of_length`, `truthTable`, `truthTable_length`, `allTruthTables`, `allTruthTables_length`, `allTruthTables_mem_length`, `countTrue`, `countTrue_le_length`, `countTrue_eq_zero_of_all_false`, `countTrue_congr`, `countTrue_all_true`, `distNat`, `distNat_zero_right`
- Combinatorial properties & natural proofs: `TruthTableProp`, `countProp`, `IsLarge`, `propLang`, `IsPConstructive`, `IsCircuitConstructive`, `isPConstructive_implies_circuitConstructive` (via `Theory.Barriers.Circuits.p_subset_ppoly`), `IsUsefulAgainst`, `IsUsefulAgainstPPoly`, `IsNaturalProof`, `IsPNaturalProof`, `isPNaturalProof_implies_isNaturalProof`
- Circuit seed specialization: `remapWire`, `remapGate`, `seedConstGates`, `fixSeed`, `fixSeed_size`, `fixSeed_eval`
- Cryptographic hypothesis: `PolyPRF`, `ExistsPolyPRF`
- **Main Barrier Theorems:**
  - **`razborov_rudich_barrier : ExistsPolyPRF → ¬ ∃ C : TruthTableProp, IsNaturalProof C`**
  - **`razborov_rudich_p_constructive : ExistsPolyPRF → ¬ ∃ C : TruthTableProp, IsPNaturalProof C`**
- Tightness / non-vacuity: `constTrueProp`, `constTrueProp_large_and_constructive`

### `src/Obstructions/DeadEnds.lean` & `Tests/FiniteCases.lean`
- `DeadEnds.lean` imports `Obstructions.NaturalProofs` and documents `razborov_rudich_barrier` / `razborov_rudich_p_constructive` as verified.
- 4 `#guard` checks in `Tests/FiniteCases.lean` verifying `(allTruthTables 2).length == 16`, `countProp 2 constTrueProp == 16`, and `fixSeed` evaluation on a 2-input AND gate.
