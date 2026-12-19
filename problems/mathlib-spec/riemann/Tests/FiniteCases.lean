import Core.Defs
import Tests.NonVacuity

/-!
# Tests — Sanity Checks (Riemann Hypothesis)
-/

namespace Tests.FiniteCases

example : Core.Defs.OnCriticalLine Tests.NonVacuity.halfPoint.s := by
  unfold Core.Defs.OnCriticalLine Tests.NonVacuity.halfPoint
  norm_num

end Tests.FiniteCases
