# Milestone 7a Audit Snapshot — Proof Complexity: Tree-Like Resolution & `PHP_n` Lower Bound

- **Date:** 2026-12-21
- **Commit:** `84f17de` (`Prove exponential tree-like Resolution lower bound for PHP_n`)
- **Lean / Mathlib Version:** `v4.36.0` (pure core Lean 4 in `ResolutionPHP.lean`, no Mathlib imports)
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (zero errors, zero warnings in `Theory.Frontier.ResolutionPHP` and `Tests.FiniteCases`)
- **Axiom Audit:** `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Modules Added / Updated
- `src/Theory/Frontier/ResolutionPHP.lean` (new, 815 lines; covered by static escape-hatch scan)
- `src/Theory.lean` (added `import Theory.Frontier.ResolutionPHP`)
- `Tests/FiniteCases.lean` (added 4 `#guard` tests: `phpCNF 1` length 3, `phpCNF 2` length 9, `php1_refutation.leaves == 3`, `php1_refutation.size == 5`)

## Kernel-Verified Definitions & Theorems (`Theory.Frontier.ResolutionPHP`)
- `TreeRes (φ : CNF) : Clause → Type` (inductive tree-like Resolution proof system with `axiom_` and `resolve` subsuming weakening)
- `TreeResRefutation (φ : CNF) : Type := TreeRes φ []`
- `TreeRes.leaves`, `TreeRes.size`, `TreeRes.leaves_pos`, `TreeRes.size_eq_two_mul_leaves_sub_one`
- `treeRes_derives_sound : TreeRes φ c → evalCNF φ a = true → evalClause c a = true`
- `treeRes_sound : TreeResRefutation φ → ¬ Satisfiable φ`
- `phpVar`, `pigeonClause`, `pigeonClauses`, `holeClauses`, `phpCNF`
- `phpCNF_size_le : (phpCNF n).length ≤ (n + 1) + n * ((n + 1) * (n + 1))`
- `phpCNF_unsat : ∀ n, ¬ Satisfiable (phpCNF n)`
- `php1_refutation : TreeResRefutation (phpCNF 1)` (`leaves = 3`, `size = 5`)
- `AdvState`, `pigeonMatched`, `holeMatched`, `forbidCount`, `ValidState`, `falsifiesLit`, `falsifiesClause`
- **`treeRes_php_lower_bound : ∀ (n : Nat) (π : TreeResRefutation (phpCNF n)), 2 ^ (n / 2) ≤ π.leaves ∧ 2 ^ (n / 2 + 1) - 1 ≤ π.size`**
