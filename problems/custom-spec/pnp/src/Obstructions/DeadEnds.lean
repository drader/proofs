import Obstructions.Relativization

/-!
# Obstructions — Known Complexity-Theoretic Barriers (P vs NP)

Any genuine proof of `P ≠ NP` must simultaneously bypass three classical barriers:
1. **Relativization** (Baker–Gill–Solovay, 1975): Formalized in
   `Obstructions.Relativization.baker_gill_solovay` — there exist oracles `O₁, O₂`
   with `P^{O₁} = NP^{O₁}` and `P^{O₂} ≠ NP^{O₂}`.
2. **Natural Proofs** (Razborov–Rudich, 1997): Assuming one-way functions exist,
   no "large" and "constructive" circuit property can separate P from NP.
3. **Algebrization** (Aaronson–Wigderson, 2009): Even non-relativizing algebraic
   techniques (like IP = PSPACE) fail against algebraic oracle extensions.

See `wiki/concepts/three-barriers.md` and `wiki/obstructions/classic-barriers.md`.
-/

namespace Obstructions.DeadEnds

end Obstructions.DeadEnds
