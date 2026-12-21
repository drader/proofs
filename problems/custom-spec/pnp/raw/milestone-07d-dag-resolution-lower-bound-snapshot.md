# Milestone 7d Audit Snapshot — Unconditional Exponential Lower Bound for General (DAG) Resolution via Tseitin Formulas

- **Date:** 2026-12-21
- **Commit:** `eb955a5` (`Prove unconditional exponential General DAG Resolution lower bound via Tseitin formulas`)
- **Lean Version:** `v4.36.0` (pure core Lean 4, zero Mathlib imports in `DAGResolutionLowerBound.lean`)
- **Audit Command:** `cd problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Outcome:** `[OK] All static, build, and axiom checks passed.`
  - Static escape-hatch scan (`src/` excluding `Obstructions/`): `[PASS] No escape hatches detected in production sources.`
  - Build: `44 jobs` (library) + `30 jobs` (tests) + `20 jobs` (audit), **zero warnings** in `DAGResolutionLowerBound.lean`, `Theory.lean`, and `Tests/FiniteCases.lean`.
  - Axiom audit: `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Modules Added / Updated
- `src/Theory/Frontier/DAGResolutionLowerBound.lean` (new, 1,329 lines)
- `src/Theory.lean` (added `import Theory.Frontier.DAGResolutionLowerBound`)
- `Tests/FiniteCases.lean` (added 4 `#guard` tests for `completeGraph 3`, `incidentEdges`, `totalCharge singleOddCharge`, and `triangleTseitin`)

## Kernel-Verified Declarations (`Theory.Frontier.DAGResolutionLowerBound`)
- **Section 1 — Finite Simple Graphs, Parity CNF & Tseitin Formulas:**
  - `FinGraph`, `incidentEdges`, `incidentEdges_nodup`, `mem_incidentEdges_iff`
  - `xorAssign`, `parityCNF`, `evalCNF_parityCNF`, `parityCNF_width_le`, `parityCNF_vars_mem`
  - `tseitinCNF`, `evalCNF_tseitinCNF`, `tseitinCNF_width_le`, `tseitinCNF_vars_lt`
- **Section 2 — Mod-2 Handshaking & Unsatisfiability:**
  - `xorOver`, `totalCharge`, `singleOddCharge`, `totalCharge_singleOddCharge`
  - `tseitinCNF_unsat : totalCharge σ G.numVerts = true → ¬ Satisfiable (tseitinCNF G σ)`
- **Section 3 — Boundary Edges, Single-Edge Flip & Proper-Subset Satisfiability:**
  - `vertCard`, `boundaryEdges`, `boundaryEdges_nodup`, `IsConnected`, `SatSubset`, `flipEdge`
  - `satSubset_of_proper : IsConnected G → ∀ k S, vertCard G.numVerts S = k → k < G.numVerts → ∃ a, SatSubset G σ S a`
- **Section 4 — BSW (2001) Tseitin Width & Exponential DAG/Tree Lower Bounds:**
  - `ImpliesClause`, `HasWitness`
  - `tseitin_dag_width_lower_bound : e ≤ π.width` (for connected `G` with `G.numVerts ≥ 3` and edge-expansion `≥ e` on `(n / 3, 2 * (n / 3)]`)
  - `tseitin_dag_exp_lower_bound : 2 ^ q ≤ π.size` (general DAG Resolution)
  - `tseitin_tree_exp_lower_bound : 2 ^ d ≤ π.leaves` (tree-like Resolution)
- **Section 5 — Concrete Zero-Hypothesis Instantiation (`completeGraph n`):**
  - `completeEdges`, `mem_completeEdges_iff`, `completeGraph`, `completeEdges_length` (`2 * m = n * (n - 1)`), `completeGraph_deg_le` (`≤ n`), `completeGraph_boundary_ge` (`|S| * (n - |S|) ≤ |∂(S)|`), `completeGraph_connected`
  - `completeGraph_tseitin_dag_exp_lower_bound : 21 ≤ n → (π : DagResRefutation (tseitinCNF (completeGraph n) singleOddCharge)) → 2 ^ ((n / 3) ^ 2 / 52) ≤ π.size`
  - `triangleTseitin`, `triangleTseitin_unsat`
