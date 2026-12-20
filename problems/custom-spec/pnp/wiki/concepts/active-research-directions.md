# Concept: Active Research Directions on P vs NP

Modern research programs explicitly engineered to avoid [[three-barriers]]:

1. **Geometric Complexity Theory (GCT)** — Uses algebraic geometry and representation theory (orbit closures of permanent vs. determinant) to bypass Natural Proofs.
2. **Williams's Algorithmic Method** — Converts non-trivial satisfiability algorithms (faster than brute force) into circuit lower bounds (e.g., $\mathrm{NEXP} \not\subseteq \mathrm{ACC}^0$), bypassing both relativization and natural proofs via non-relativizing diagonalization + PCPs.
3. **Meta-Complexity (MCSP & Time-Bounded Kolmogorov Complexity)** — Studies the complexity of computing complexity itself (minimum circuit size, $K^t$), with deep links to one-way functions and average-case hardness.
4. **Proof Complexity** — Establishes lower bounds on propositional proof systems (Resolution, Cutting Planes, Frege, Extended Frege) as a structured ladder toward $\mathrm{NP} \neq \mathrm{coNP}$ (which implies $\mathrm{P} \neq \mathrm{NP}$).

## Next Lean Milestones Before Attacking Barriers
- Prove `P ⊆ NP` (`InP L → InNP L`) in `src/Theory/Ground/`.
- Formalize `CNF` / `3-SAT` and prove `ThreeSAT ∈ NP`.
- Formalize polynomial-time many-one reductions (`≤_p`) and prove closure of `InP` under `≤_p`.
