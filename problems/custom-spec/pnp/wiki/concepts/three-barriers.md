# Concept: The Three Classic Barriers to P vs NP

Any candidate proof strategy for `P ≠ NP` must be checked against three formal impossibility barriers before investing significant Lean formalization effort.

## 1. Relativization (Baker–Gill–Solovay, 1975) `[FROM_RAW_SOURCE]`
- **Statement:** There exist oracles $A$ and $B$ such that $\mathrm{P}^A = \mathrm{NP}^A$ and $\mathrm{P}^B \neq \mathrm{NP}^B$ (`raw/cook-2000-clay-summary.md`).
- **Implication:** Any proof technique that treats Turing machines purely as black boxes (such as standard diagonalization or simulation) cannot resolve P vs NP.

## 2. Natural Proofs (Razborov–Rudich, 1997) `[FROM_RAW_SOURCE]`
- **Statement:** Under standard cryptographic assumptions (existence of strong pseudorandom function generators), no proof of super-polynomial circuit lower bounds can rely on a Boolean-function property that is simultaneously *useful*, *large*, and *constructive* (`raw/cook-2000-clay-summary.md`).
- **Implication:** Combinatorial circuit lower-bound arguments must either be non-constructive, non-large, or break standard cryptography.

## 3. Algebrization (Aaronson–Wigderson, 2009) `[FROM_RAW_SOURCE]`
- **Statement:** Extends relativization to low-degree polynomial extensions of oracles; rules out standard arithmetization techniques (such as those proving $\mathrm{IP} = \mathrm{PSPACE}$) on their own (`raw/cook-2000-clay-summary.md`).

## Links
- See [[classic-barriers]] in `wiki/obstructions/` for planned Lean formalizations under `src/Obstructions/`.
- See [[active-research-directions]] for approaches explicitly designed to bypass these barriers.
