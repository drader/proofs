---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Frontier.ResolutionPHP
tags:
  - proof-complexity
  - resolution
  - pigeonhole-principle
  - lower-bound
  - phase-3
---

# Proof Complexity: Tree-Like Resolution & `PHP_n` Exponential Lower Bound

**Milestone 7a** opens Phase 3 (Modern Frontier) by proving an unconditional exponential proof-size lower bound in propositional proof complexity, directly over our `CNF` representation from [[boolean-satisfiability-and-3sat]].

## Context: The Cook–Reckhow Program & Barrier Awareness

Under the Cook–Reckhow theorem, `NP = coNP` if and only if there exists a *polynomially bounded* propositional proof system (one admitting polynomial-size refutations for every unsatisfiable CNF). Separating `NP` from `coNP` — which implies `P ≠ NP` — therefore reduces to proving super-polynomial proof-size lower bounds for increasingly strong proof systems. Because propositional proof complexity analyzes specific combinatorial tautologies (such as `PHP_n`) rather than large random sets of truth tables or black-box oracles, it operates outside the direct scope of [[three-barriers]] (specifically [[relativization-barrier]] and [[natural-proofs-barrier]]; see [[active-research-directions]]).

## Formalization (`Theory.Frontier.ResolutionPHP`)

All definitions and theorems are formalized in pure core Lean 4 (no Mathlib imports) over `Theory.Ground.SAT` (`Literal`, `Clause`, `CNF`), verified under standard axioms `[propext, Classical.choice, Quot.sound]` in commit `84f17de`:

1. **Tree-Like Resolution (`TreeRes`, `TreeResRefutation`):**
   - Inductive derivation trees `TreeRes φ c` with `axiom_` leaves (`c ∈ φ`) and `resolve` steps (which subsume clause weakening).
   - Size metrics `TreeRes.leaves` and `TreeRes.size`, with `TreeRes.leaves_pos` (`1 ≤ π.leaves`) and `TreeRes.size_eq_two_mul_leaves_sub_one` (`π.size = 2 * π.leaves - 1`).
   - **Soundness (`treeRes_derives_sound`, `treeRes_sound`):** Every tree-like Resolution refutation of `φ` certifies `¬ Satisfiable φ`.
2. **Pigeonhole Principle CNF (`phpCNF n`):**
   - Encodes `n + 1` pigeons into `n` holes using variable indices `phpVar n i j = i * n + j`, `pigeonClauses n`, and `holeClauses n`.
   - **Polynomial formula size (`phpCNF_size_le`):** `(phpCNF n).length ≤ (n + 1) + n * ((n + 1) * (n + 1))`.
   - **Combinatorial unsatisfiability (`phpCNF_unsat`):** Proved via finite injection contradiction (`no_inj_succ_to_self`) using computable `List.find?` witness extraction.
   - **Concrete refutation (`php1_refutation`):** Explicit `TreeResRefutation (phpCNF 1)` with `leaves = 3` and `size = 5`, regression-tested in `Tests/FiniteCases.lean`.
3. **Unconditional Exponential Lower Bound (`treeRes_php_lower_bound`):**
   - Uses an **eager-matching Prover–Adversary game** (`AdvState`, `ValidState`, `falsifiesLit`, `falsifiesClause`) maintaining a partial injection `matched` of size `≤ n / 2` and a disjoint list `forbid` of forbidden edges with `forbidCount n st.forbid i < n / 2` for every unmatched pigeon `i`.
   - Counting helpers (`holeMatched_filter_length_le`, `exists_free_hole`, `exists_free_hole_ne`) guarantee that no axiom of `phpCNF n` can be falsified while `matched.length < n / 2` (`validState_not_falsifies_axiom`).
   - Whenever an unmatched pigeon `i` reaches `forbidCount = n / 2 - 1` on a queried variable `p_{i,j}`, the adversary forces **both** subtrees to advance `matched.length` by `1` (matching `(i, j)` on the right branch and eagerly matching `(i, j*)` for a free `j* ≠ j` on the left branch), yielding `2 ^ (n / 2 - st.matched.length) ≤ π.leaves` (`treeRes_php_leaves_ge`).
   - **Main theorem (`treeRes_php_lower_bound`):** For every `n : Nat` and every `π : TreeResRefutation (phpCNF n)`:
     $$2^{\lfloor n / 2 \rfloor} \le \pi.\text{leaves} \quad\text{and}\quad 2^{\lfloor n / 2 \rfloor + 1} - 1 \le \pi.\text{size}.$$

## Relation to Literature & Open Directions

- **Verified here:** Exponential tree-like Resolution lower bound for `PHP_n` (`2^{⌊n/2⌋}` leaves), matching the Prover–Delayer / Pudlák–Impagliazzo / Dantchev–Riis game framework.
- **Open frontier extensions:** General DAG-like Resolution lower bounds (Haken 1985, Ben-Sasson–Wigderson width-size trade-off), Polynomial Calculus, Cutting Planes, and Frege systems (where super-polynomial lower bounds remain a major open problem).

## Cross-References
- [[state]] — Live milestone tracker (Milestone 7a verified).
- [[index]] — Problem wiki catalog.
- [[boolean-satisfiability-and-3sat]] — Underlying `Literal`, `Clause`, `CNF`, and `Satisfiable` definitions.
- [[active-research-directions]] — Proof complexity in the broader P vs NP frontier.
- [[three-barriers]] — Why proof complexity sidesteps relativization and natural proofs.
