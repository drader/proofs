import Core.Defs

/-!
# Obstructions — Boundary Sharpness (P vs NP)

Documents why the time bound and state constraints in `Core.Defs` are non-trivial.
-/

namespace Obstructions.Sharpness

open Core.Defs

/-- A machine that runs for 0 steps cannot distinguish two different inputs:
its final state depends only on `M.start`. -/
theorem zero_step_ignores_input (M : DTM) (x y : Bitstring) :
    acceptsIn M 0 x = acceptsIn M 0 y :=
  rfl

end Obstructions.Sharpness
