# Classical & Other Problems

Mathematical problems outside the seven Clay Millennium Prize Problems.

## Mathlib-Backed Specifications (`problems/mathlib-spec/`)
- **[[flt]]** (`problems/mathlib-spec/flt/`) — Fermat's Last Theorem. Uses Mathlib's canonical `FermatLastTheorem` directly in `src/Statements.lean`.

## Custom In-Repo Specifications (`problems/custom-spec/`)
- **[[collatz]]** (`problems/custom-spec/collatz/`) — Collatz Conjecture (3n + 1 Problem). Exact formal statement locked in `src/Statements.lean`.
- **[[grh]]** (`problems/custom-spec/grh/`) — Generalized Riemann Hypothesis for Dirichlet L-functions. Exact statement over Mathlib's `DirichletCharacter.LFunction`.
- **[[goldbach]]** (`problems/custom-spec/goldbach/`) — Goldbach's Conjecture. Exact statement over Mathlib's `Nat.Prime`.
- **[[twin-primes]]** (`problems/custom-spec/twin-primes/`) — Twin Prime Conjecture. Exact statement over Mathlib's `Nat.Prime`.
- **[[legendre]]** (`problems/custom-spec/legendre/`) — Legendre's Conjecture. Exact statement over Mathlib's `Nat.Prime`.
