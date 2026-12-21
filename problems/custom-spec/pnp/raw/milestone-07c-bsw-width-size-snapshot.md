# Audit Snapshot — Milestone 7c (General DAG Resolution & Ben-Sasson–Wigderson Size–Width Trade-off)

- **Date:** 2026-12-21
- **Commit:** `694bd14` (`Prove General DAG Resolution and Ben-Sasson-Wigderson size-width trade-off`)
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Static Escape-Hatch Scan:** `[PASS] No escape hatches detected in production sources.`
- **Build:** `Build completed successfully (42 jobs)` / `(30 jobs)` / `(20 jobs)` — zero errors and zero warnings in `Theory.Frontier.BSWWidthSize` and `Tests.FiniteCases`.
- **Axiom Audit:** `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Imports:** Pure core Lean 4 (`Core.Defs`, `Theory.Ground.SAT`, `Theory.Frontier.ResolutionPHP`; zero Mathlib imports).

## Verified Definitions & Theorems (`src/Theory/Frontier/BSWWidthSize.lean`)

### Section 1: Clause Width & `cnfWidth`
- `negLit`, `negLit_negLit`, `negLit_ne`, `negLit_var`
- `dedupClause`, `mem_dedupClause`, `dedupClause_nodup`, `dedupClause_length_le`
- `clauseWidth`, `clauseWidth_nil`, `clauseWidth_singleton`, `clauseWidth_le_length`, `clauseWidth_subset`, `clauseWidth_cons_le`
- `cnfWidth`, `cnfWidth_nil`, `cnfWidth_cons`, `cnfWidth_append`, `clauseWidth_le_cnfWidth`, `cnfWidth_le_iff`

### Section 2: General (DAG-like) Resolution
- `ValidStep`, `DagDer`, `DagResRefutation`, `DagResRefutation.size`, `DagResRefutation.width`
- `dagDer_append`, `dagDer_axioms`, `dagDer_from_derived`, `dagDer_sound`
- **`dagRes_sound`** : `DagResRefutation φ → ¬ Satisfiable φ`
- `treeResToLines`, `treeRes_to_dagRes`, `treeRes_to_dagRes_size`, `php1_dag_refutation`

### Section 3: Literal Restriction, Lifting & Unit-Clause Combination
- `restrictClause`, `restrictCNF`, `restrictClause_subset`, `restrictClause_var_ne`, `restrictClause_width_le`, `restrictCNF_width_le`, `restrictClause_eq_self`, `restrictCNF_eq_self`
- `dagDer_restrict`, `restrictDagRef`
- `addLitLines`, `cnfWidth_addLitLines`, `dagDer_addLit`
- `dagDer_of_unit_and_restrict`

### Section 4: Heavy Literal Double-Counting & Variable Projection
- `allLits`, `allLits_length`, `mem_allLits`, `allLits_nodup`
- `fatClauses`, `litFreq`
- `project_dagRes_vars`

### Section 5: Ben-Sasson–Wigderson (2001) Size–Width Trade-off (General DAG Resolution)
- **`bsw_dag_size_width`** : `1 ≤ n → 1 ≤ k → k ≤ 2 * n → cnfWidth φ ≤ w₀ → (∀ c ∈ φ, ∀ l ∈ c, l.var < n) → (π : DagResRefutation φ) → π.size * (2 * n - k) ^ d < (2 * n) ^ d → ∃ ρ : DagResRefutation φ, ρ.width ≤ max w₀ k + d`
- **`bsw_dag_size_lower_bound`** : `(∀ ρ : DagResRefutation φ, max w₀ k + d < ρ.width) → (2 * n) ^ d ≤ π.size * (2 * n - k) ^ d`
- **`bsw_dag_exp_lower_bound`** : `1 ≤ n → 1 ≤ k → k < 2 * n → 2 * n ≤ r * k → cnfWidth φ ≤ w₀ → (∀ c ∈ φ, ∀ l ∈ c, l.var < n) → (∀ ρ : DagResRefutation φ, max w₀ k + q * r < ρ.width) → 2 ^ q ≤ π.size`

### Section 6: Ben-Sasson–Wigderson (2001) Size–Width Trade-off (Tree-Like Resolution)
- **`bsw_tree_size_width`** : `cnfWidth φ ≤ w₀ → (π : TreeResRefutation φ) → π.leaves < 2 ^ d → ∃ ρ : DagResRefutation φ, ρ.width ≤ w₀ + d`
- **`bsw_tree_size_lower_bound`** : `cnfWidth φ ≤ w₀ → (∀ ρ : DagResRefutation φ, w₀ + d < ρ.width) → (π : TreeResRefutation φ) → 2 ^ d ≤ π.leaves`

## Finite `#guard` Tests (`Tests/FiniteCases.lean`)
- `php1_dag_refutation.size == 5`
- `php1_dag_refutation.width == 2`
- `clauseWidth [⟨0, false⟩, ⟨1, true⟩, ⟨0, false⟩] == 2`
- `(allLits [0, 1, 2]).length == 6`
