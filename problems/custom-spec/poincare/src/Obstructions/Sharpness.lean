import Core.Defs

/-!
# Obstructions — Boundary Sharpness (Poincaré Conjecture)

Document why each hypothesis in `Core.Constraints` is necessary.
-/

namespace Obstructions.Sharpness

/-- Draft sharpness check: dropping `0 < obj.tag` fails at `tag = 0`. -/
theorem zero_fails_admissibility :
    ¬ (0 < (Core.Defs.ClosedThreeManifold.mk 0).tag) := by
  decide

end Obstructions.Sharpness
