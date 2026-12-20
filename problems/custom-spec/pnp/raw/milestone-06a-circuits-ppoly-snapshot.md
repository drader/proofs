# Milestone 6a Audit Snapshot — Boolean Circuits & `P ⊆ P/poly`

- **Date:** 2026-12-20
- **Commit:** `7b42d5e` (`Prove P ⊆ P/poly via explicit DTM-to-circuit compiler`)
- **Lean / Mathlib Version:** `v4.36.0`
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (zero errors, zero warnings in `Theory.Barriers.Circuits`)
- **Axioms (`Main.main_theorem_conditional`):** `[propext, Classical.choice, Quot.sound]`

## Modules & Verified Theorems

### `src/Theory/Barriers/Circuits.lean` (`Theory.Barriers.Circuits`)
- Straight-line Boolean circuit model: `Gate`, `evalGate`, `evalGates`, `Circuit`, `circuitSize`, `evalCircuit`, `InPPoly`
- Monotonic builder combinators: `CBuilder`, `Extends`, `emit`, `emitAnd3`, `emitOrFold`, `emitOrList`, `emitList`, `emitOrAnd3` (with `extends`, `size_le`, `wire_lt`, and `eval` lemmas)
- Explicit DTM-to-circuit compiler: `LayerWires`, `LayerValid`, `LayerMatches`, `emitInitLayer`, `emitLayerStep`, `stepGateBudget`, `emitLayers`, `dtmCircuit`
- Verified correctness and size bounds:
  - `dtmCircuit_size_le : circuitSize (dtmCircuit M S n) ≤ (4 * tblWidth S + M.numStates) + S * stepGateBudget M S`
  - `dtmCircuit_eval : evalCircuit (dtmCircuit M S x.length) x = acceptsIn M S x`
  - **`p_subset_ppoly : InP L → InPPoly L`**

### `Tests/FiniteCases.lean`
- `#guard` checks verifying `evalCircuit (dtmCircuit acceptAllDTM 2 2) [true, false] == true` and `evalCircuit (dtmCircuit rejectAllDTM 2 2) [true, false] == false`.
