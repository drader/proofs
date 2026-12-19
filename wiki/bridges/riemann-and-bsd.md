# Bridge: Riemann Hypothesis & Birch–Swinnerton-Dyer

Tracks shared machinery, Lean formalization components, and mathematical analogies between [[riemann]] and [[bsd]].

## Shared Infrastructure
- Both center on [[l-functions]] (analytic continuation, functional equations, behavior inside the critical strip).
- Modularity and automorphic forms connect elliptic-curve $L$-functions in [[bsd]] with general $L$-series studied alongside [[riemann]].

## Open Cross-Problem Questions
- `[CONJECTURE]` Which Mathlib analytic-number-theory lemmas (Dirichlet series, Mellin transforms, Euler products) can be factored into shared libraries usable by both `problems/mathlib-spec/riemann/` and `problems/custom-spec/bsd/`?
