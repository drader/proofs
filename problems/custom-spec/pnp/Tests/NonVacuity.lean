import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (P vs NP Problem)
-/

namespace Tests.NonVacuity

def sampleConfig : Core.Constraints.ComplexityModel where
  obj := ⟨1⟩
  admissible := by decide

theorem constraints_nonempty : Nonempty Core.Constraints.ComplexityModel :=
  ⟨sampleConfig⟩

end Tests.NonVacuity
