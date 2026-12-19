import Core.Defs

namespace Obstructions.Sharpness

theorem zero_not_on_critical_line : ¬ Core.Defs.OnCriticalLine (0 : Complex) := by
  unfold Core.Defs.OnCriticalLine
  norm_num

end Obstructions.Sharpness
