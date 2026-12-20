/-!
# Obstructions — Known Complexity-Theoretic Barriers (P vs NP)

Any genuine proof of `P ≠ NP` must simultaneously bypass three classical barriers:
1. **Relativization** (Baker–Gill–Solovay, 1975): There exist oracles `A, B`
   with `P^A = NP^A` and `P^B ≠ NP^B`.
2. **Natural Proofs** (Razborov–Rudich, 1997): Assuming one-way functions exist,
   no "large" and "constructive" circuit property can separate P from NP.
3. **Algebrization** (Aaronson–Wigderson, 2009): Even non-relativizing algebraic
   techniques (like IP = PSPACE) fail against algebraic oracle extensions.

See `wiki/concepts/three-barriers.md` and `wiki/obstructions/classic-barriers.md`.
Formal oracle-machine counterexamples will be added here as the theory grows.
-/

namespace Obstructions.DeadEnds

end Obstructions.DeadEnds
