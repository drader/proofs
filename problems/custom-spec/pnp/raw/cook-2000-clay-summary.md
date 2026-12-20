# Reference Note: Clay Millennium Problem — P versus NP (Stephen Cook, 2000)

- **Source:** Stephen Cook, *The P versus NP Problem*, Clay Mathematics Institute Millennium Problem Description (2000).
- **Core Question:** Does every decision problem whose solutions can be verified in polynomial time by a deterministic Turing machine (`NP`) also admit a polynomial-time deterministic algorithm (`P`)?
- **Canonical Complete Problem (Cook–Levin Theorem, 1971):** Boolean Satisfiability (`SAT`, and `3-SAT`) is NP-complete under polynomial-time many-one reductions; hence `P = NP ↔ SAT ∈ P`.
- **Major Known Obstructions:**
  1. Relativization — Baker, Gill, Solovay (1975).
  2. Natural Proofs — Razborov, Rudich (1997).
  3. Algebrization — Aaronson, Wigderson (2009).
