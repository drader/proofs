---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Frontier.DAGResolutionLowerBound
tags:
  - proof-complexity
  - dag-resolution
  - tseitin-formulas
  - expansion
  - exponential-lower-bound
---

# Unconditional Exponential Lower Bound for General (DAG) Resolution via Tseitin Formulas

Kernel-verified end-to-end unconditional exponential lower bound for **General (DAG-like) Resolution** in `src/Theory/Frontier/DAGResolutionLowerBound.lean` (commit `eb955a5`, pure core Lean 4, zero Mathlib imports, zero warnings). This milestone instantiates the [[dag-resolution-bsw-width-size|Ben-Sasson–Wigderson (2001) Size–Width Trade-off]] with **Tseitin parity formulas on expanding graphs**, completing the Proof Complexity chain begun in [[proof-complexity-resolution-php]].

## Architecture & Verified Theorems

### 1. Finite Simple Graphs & Tseitin CNF Encoding
- `FinGraph`: finite loopless graph on vertices `0 .. numVerts - 1` whose edge indices `0 .. edges.length - 1` serve as propositional variables.
- `parityCNF es target`: exact recursive CNF encoding of `xorAssign a es = target` (`evalCNF_parityCNF`) with width bounded by `es.length` (`parityCNF_width_le`).
- `tseitinCNF G σ`: conjunction of `parityCNF (incidentEdges G v) (σ v)` across all `v < G.numVerts` (`evalCNF_tseitinCNF`, `tseitinCNF_width_le`, `tseitinCNF_vars_lt`).
- **`tseitinCNF_unsat`**: mod-2 handshaking (`xorOver_swap` + `xorOver_pair_eq_false`) proves every odd-charge Tseitin formula (`totalCharge σ G.numVerts = true`, instantiated by `singleOddCharge`) is unsatisfiable.

### 2. Semantic Witness Measure & BSW Width Lower Bound
- **Proper-subset satisfiability (`satSubset_of_proper`)**: in any connected graph (`IsConnected G`), every proper vertex subset `S ⊊ V` admits an assignment satisfying all parity constraints in `S`, proved by induction on `|S|` via boundary single-edge flipping (`flipEdge`, `satSubset_flip_boundary`).
- **Subadditive witness complexity (`HasWitness`)**: `HasWitness G σ c k` holds when some `S` of cardinality `≤ k` semantically implies clause `c` (`ImpliesClause`). Axioms have witness `≤ 1`, weakening preserves witness size, resolution is subadditive (`k₁ + k₂`), and the empty clause `[]` requires witness `≥ G.numVerts` (`hasWitness_nil_ge`).
- **Mid-size witness & boundary forcing**: every DAG Resolution refutation contains a clause `c` whose minimal witness `S` satisfies `n / 3 < |S| ≤ 2 * (n / 3)` (`dagDer_exists_mid_clause`). Minimality forces every boundary edge `e ∈ ∂(S)` to appear in `c` (`minimal_witness_boundary_in_clause`), yielding **`tseitin_dag_width_lower_bound`** (`e ≤ π.width`).

### 3. End-to-End Exponential Lower Bounds
- **`tseitin_dag_exp_lower_bound`**: feeds `tseitin_dag_width_lower_bound` into `bsw_dag_exp_lower_bound` (from [[dag-resolution-bsw-width-size]]) to prove `2 ^ q ≤ π.size` for any expanding graph `G`.
- **`tseitin_tree_exp_lower_bound`**: feeds `tseitin_dag_width_lower_bound` into `bsw_tree_size_lower_bound` to prove `2 ^ d ≤ π.leaves`.

### 4. Zero-Hypothesis Unconditional Instantiation (`completeGraph n`)
- `completeGraph n` (`K_n`) is constructed explicitly with proved edge count `2 * m = n * (n - 1)` (`completeEdges_length`), degree bound `≤ n` (`completeGraph_deg_le`), connectivity (`completeGraph_connected`), and quadratic edge expansion `|S| * (n - |S|) ≤ |∂(S)|` (`completeGraph_boundary_ge`).
- **`completeGraph_tseitin_dag_exp_lower_bound`**: for every `n ≥ 21`, every General (DAG) Resolution refutation `π` of `tseitinCNF (completeGraph n) singleOddCharge` satisfies
  `2 ^ ((n / 3) ^ 2 / 52) ≤ π.size`,
  yielding a zero-hypothesis unconditional exponential (`2 ^ Ω(m)`) lower bound for General DAG Resolution.

## Connections
- Feeds directly into [[dag-resolution-bsw-width-size]] and extends [[proof-complexity-resolution-php]] from tree-like to general DAG Resolution.
- Part of the Proof Complexity frontier tracked in [[active-research-directions]], [[state]], and [[index]].
