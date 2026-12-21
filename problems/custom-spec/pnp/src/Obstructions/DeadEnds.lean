import Obstructions.Relativization
import Obstructions.NaturalProofs
import Obstructions.Algebrization

/-!
# Obstructions — Known Complexity-Theoretic Barriers (P vs NP)

Any genuine proof of `P ≠ NP` must simultaneously bypass three classical barriers:
1. **Relativization** (Baker–Gill–Solovay, 1975): Formalized in
   `Obstructions.Relativization.baker_gill_solovay` — there exist oracles `O₁, O₂`
   with `P^{O₁} = NP^{O₁}` and `P^{O₂} ≠ NP^{O₂}`.
2. **Natural Proofs** (Razborov–Rudich, 1997): Formalized in
   `Obstructions.NaturalProofs.razborov_rudich_barrier` and
   `Obstructions.NaturalProofs.razborov_rudich_p_constructive` — assuming a
   `P/poly`-computable PRF exists (`ExistsPolyPRF`), no large and constructive
   combinatorial property can separate `P/poly`.
3. **Algebrization** (Aaronson–Wigderson, 2009): Formalized in
   `Obstructions.Algebrization.algebrization_barrier` (`exists_alg_collapse` and
   `exists_alg_separation`) over the canonical multilinear extension `mleOracle`.

See `wiki/concepts/three-barriers.md` and `wiki/obstructions/classic-barriers.md`.
-/

namespace Obstructions.DeadEnds

end Obstructions.DeadEnds
