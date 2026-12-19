import Core.Defs

/-!
# Obstructions — Boundary Sharpness (Riemann Hypothesis)
-/

namespace Obstructions.Sharpness

/-- Trivial zeros lie outside the critical line (`Re(-2) ≠ 1/2`). -/
theorem trivial_zero_not_on_critical_line :
    ¬ Core.Defs.OnCriticalLine (-2 : Complex) := by
  unfold Core.Defs.OnCriticalLine
  norm_num

end Obstructions.Sharpness
