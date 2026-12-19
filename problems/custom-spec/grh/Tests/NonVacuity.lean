import Core.Constraints

namespace Tests.NonVacuity

def halfPoint : Core.Constraints.CriticalStripPoint where
  s := (1 / 2 : Complex)
  re_pos := by norm_num
  re_lt_one := by norm_num

theorem strip_nonempty : Nonempty Core.Constraints.CriticalStripPoint :=
  ⟨halfPoint⟩

end Tests.NonVacuity
