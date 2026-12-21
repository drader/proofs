---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Frontier.BSWWidthSize
tags:
  - proof-complexity
  - resolution
  - dag-resolution
  - size-width-tradeoff
  - ben-sasson-wigderson
  - frontier
---

# General (DAG) Resolution & Ben-Sasson–Wigderson Size–Width Trade-off

Milestone 7c extends [[proof-complexity-resolution-php]] from tree-like Resolution to **general (DAG-like) Resolution** and formalizes the **Ben-Sasson–Wigderson (2001) Size–Width Trade-off Theorems** for both general DAG and tree-like Resolution in pure core Lean 4 (`src/Theory/Frontier/BSWWidthSize.lean`, commit `694bd14`).

## Why This Matters for P vs NP

In the Cook–Reckhow proof-complexity program (see [[active-research-directions]]), proving super-polynomial lower bounds for stronger propositional proof systems is a necessary step toward `NP ≠ coNP` and `P ≠ NP`. While tree-like Resolution lower bounds ([[proof-complexity-resolution-php]]) can be proved via Prover–Adversary games, **general (DAG-like) Resolution** allows arbitrary clause reuse and is exponentially stronger than tree-like Resolution.

Ben-Sasson and Wigderson (2001) reduced proving exponential **size** lower bounds in general Resolution to proving linear **width** lower bounds: any CNF over $n$ variables of initial width $w_0$ whose minimum refutation width is $W$ requires general DAG Resolution size $2^{\Omega((W - w_0)^2 / n)}$ (and tree-like size $2^{W - w_0}$).

## Kernel-Verified Formalization (`Theory.Frontier.BSWWidthSize`)

### 1. Clause Width & General DAG Resolution
- **Deduplicated Width:** `clauseWidth c := (dedupClause c).length` counts distinct literals, with subset monotonicity (`clauseWidth_subset`), `clauseWidth_cons_le`, and formula/proof width `cnfWidth` (`cnfWidth_le_iff`).
- **DAG Derivations:** `DagDer φ lines` stores derivations in reverse chronological order where each line satisfies `ValidStep φ prev c` (axiom from `φ`, weakening of an earlier line, or binary resolution with optional weakening). `DagResRefutation φ` packages a valid derivation containing `[]`.
- **Soundness & Embedding:**
  - `dagRes_sound : DagResRefutation φ → ¬ Satisfiable φ`
  - `treeRes_to_dagRes : TreeResRefutation φ → DagResRefutation φ` preserving exact size (`treeRes_to_dagRes_size`), instantiated concretely as `php1_dag_refutation` (size 5, width 2).

### 2. Literal Restriction, Lifting & Unit Combination
- `restrictClause l c` and `restrictCNF l φ` set literal `l = true` (dropping satisfied clauses and removing `negLit l`), preserving validity (`dagDer_restrict`, `restrictDagRef`) and never increasing width (`restrictCNF_width_le`).
- `dagDer_addLit` lifts a width-$W$ refutation of $\varphi|_{l=1}$ back to a width-$(W+1)$ derivation of the unit clause `[negLit l]` from $\varphi$.
- `dagDer_of_unit_and_restrict` combines a width-$W$ derivation of `[negLit l]` from $\varphi$ with a width-$W$ refutation of $\varphi|_{l=0}$ into a width-$W$ refutation of $\varphi$ by resolving every surviving clause with `[negLit l]`.

### 3. Heavy-Literal Double Counting & Variable Projection
- `project_dagRes_vars` eliminates any auxiliary variables $\ge n$ from a DAG refutation of $\varphi$ without increasing proof size.
- `fatClauses k π` collects all clauses of width $> k$. Double-counting over `allLits V` (`sum_litFreq_ge`) yields the Heavy Literal Lemma (`exists_heavy_literal`): some literal $l$ over $V$ appears in at least $|F| \cdot k / (2|V|)$ fat clauses, so restricting by $l$ reduces the fat-clause count by a factor of at least $(1 - k / (2n))$.

### 4. Ben-Sasson–Wigderson (2001) Size–Width Theorems
- **General DAG Resolution (`bsw_dag_size_width`, `bsw_dag_size_lower_bound`):**
  For any CNF $\varphi$ over $n \ge 1$ variables with `cnfWidth φ ≤ w₀` and $1 \le k \le 2n$, if every DAG refutation has width $> \max(w_0, k) + d$, then every DAG refutation $\pi$ satisfies:
  $$(2n)^d \le \pi.\text{size} \cdot (2n - k)^d.$$
- **Explicit Base-2 Exponential Bound (`bsw_dag_exp_lower_bound`):**
  Using an elementary core-Lean Bernoulli inequality (`bernoulli_aux`, `bernoulli_two_pow`), whenever $2n \le r \cdot k$ and every DAG refutation has width $> \max(w_0, k) + q \cdot r$, every DAG refutation $\pi$ has size $\ge 2^q$ (yielding $2^{\Omega((W - w_0)^2 / n)}$).
- **Tree-Like Resolution (`bsw_tree_size_width`, `bsw_tree_size_lower_bound`):**
  If every DAG refutation of $\varphi$ has width $> w_0 + d$, then every tree-like refutation $\pi$ of $\varphi$ has at least $2^d$ leaves.

## Connections
- Built directly over [[boolean-satisfiability-and-3sat]] (`Theory.Ground.SAT`) and [[proof-complexity-resolution-php]] (`Theory.Frontier.ResolutionPHP`).
- Complements [[unconditional-circuit-lower-bounds]] as the second pillar of Phase 3 unconditional lower bounds in [[state]] and [[index]].
