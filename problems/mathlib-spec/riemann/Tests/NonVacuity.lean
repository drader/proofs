import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Riemann Hypothesis)
-/

namespace Tests.NonVacuity

/-- Concrete witness inside the critical strip: `s = 1/2`. -/
def halfPoint : Core.Constraints.CriticalStripPoint where
  s := (1 / 2 : Complex)
  re_pos := by norm_num
  re_lt_one := by norm_num

theorem critical_strip_nonempty : Nonempty Core.Constraints.CriticalStripPoint :=
  ⟨halfPoint⟩

end Tests.NonVacuity
