import Core.Defs

/-!
# Obstructions — Boundary Sharpness (Yang–Mills Existence and Mass Gap)

Document why each hypothesis in `Core.Constraints` is necessary.
-/

namespace Obstructions.Sharpness

/-- Draft sharpness check: dropping `0 < obj.tag` fails at `tag = 0`. -/
theorem zero_fails_admissibility :
    ¬ (0 < (Core.Defs.CompactSimpleGaugeGroup.mk 0).tag) := by
  decide

end Obstructions.Sharpness
