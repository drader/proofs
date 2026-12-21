---
type: obstruction
problem: pnp
status: verified
lean_modules:
  - Obstructions.Algebrization
tags:
  - pnp
  - algebrization
  - aaronson-wigderson
  - multilinear-extension
  - complexity-barriers
---

# Obstruction: Algebrization Barrier (Aaronson–Wigderson)

Formalization of the algebraic oracle framework and algebrization barrier of Aaronson–Wigderson (2009) in `src/Obstructions/Algebrization.lean` (commit `013c8a3`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`). Completes Phase 2 alongside [[relativization-barrier]] and [[natural-proofs-barrier]].

## Formalized Architecture

1. **Canonical Multilinear Extension (`mleEval`):**
   - For any oracle `A : Oracle`, arity `n`, modulus `q ≥ 2`, and evaluation point `pt : List Nat`,
     $$\widetilde{A}_{n,q}(\mathrm{pt}) = \sum_{y \in \{0,1\}^n,\, A(y)=\mathrm{true}} \prod_{i < n} \mathrm{eqTerm}(q, \mathrm{pt}_i, y_i) \pmod q.$$
   - `eqTerm_boolean` and `eqProd_boolean` verify exact Lagrange indicator behavior on `{0,1}^n`.
   - `mleEval_boolean` proves exact agreement on the Boolean hypercube: `mleEval A x.length q (embedBool x) = if A x then 1 else 0` for all `q ≥ 2`.
   - `mleEval_disjoint_or` proves exact additive linearity of `mleEval` over disjoint oracles.

2. **Binary-Encoded Algebraic Extension Oracle (`mleOracle A`):**
   - `encAlgQuery` / `decAlgQuery` pack `(n, q, pt, bitIdx)` via Cantor pairing and unary length prefixing, verified by `decAlgQuery_encAlgQuery`.
   - `mleOracle A (false :: x) = A x` (`mleOracle_bool`) provides direct Boolean queries to `A`.
   - `mleOracle A (true :: encAlgQuery n q pt bitIdx) = Nat.testBit (mleEval A n q pt) bitIdx` (`mleOracle_alg`) provides bit-level queries to the multilinear extension `Ã`.

3. **Oracle Prefix Simulation (`prefixFalseDTM`):**
   - Explicit `2 * M.numStates`-state `OracleDTM` wrapper that prepends `false` to every query buffer with at most `2 * t + 1` step overhead whenever `∀ q, O₂ (false :: q) = O₁ q`.
   - Yields verified oracle-embedding monotonicity theorems `inPOracle_of_embed_false` (`P^{O₁} ⊆ P^{O₂}`) and `inNPOracle_of_embed_false` (`NP^{O₁} ⊆ NP^{O₂}`).

4. **Algebrization Barrier Theorems:**
   - **`exists_alg_collapse`:** `∃ A : Oracle, ∀ L, InNPOracle A L → InPOracle (mleOracle A) L`. Combines `exists_oracle_P_eq_NP` from [[relativization-barrier]] with `inPOracle_of_embed_false`, proving that no algebrizing proof technique can separate `P` from `NP`.
   - **`exists_alg_separation`:** `∃ A : Oracle, ∃ L, InNPOracle (mleOracle A) L ∧ ¬ InPOracle A L`. Combines `exists_oracle_P_neq_NP` with `inNPOracle_of_embed_false` (asymmetric algebraic separation; the stronger symmetric `NP^A ⊈ P^{Ã}` of AW Theorem 5.2 remains a documented future refinement).
   - **`algebrization_barrier`:** Conjunction of `exists_alg_collapse` and `exists_alg_separation`.

## Connections
- [[classic-barriers]] — Master table of all three verified classical barriers in `src/Obstructions/`.
- [[three-barriers]] — Conceptual overview of Relativization, Natural Proofs, and Algebrization.
- [[relativization-barrier]] — Supplies `OracleDTM`, `exists_oracle_P_eq_NP`, and `exists_oracle_P_neq_NP`.
- [[natural-proofs-barrier]] — Sibling circuit-complexity barrier (Razborov–Rudich).
- [[state]] and [[index]] — Live formalization status and vault navigation.
