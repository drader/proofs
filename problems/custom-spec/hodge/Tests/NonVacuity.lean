import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Hodge Conjecture)
-/

namespace Tests.NonVacuity

def sampleConfig : Core.Constraints.HodgeClassData where
  obj := ⟨1⟩
  admissible := by decide

theorem constraints_nonempty : Nonempty Core.Constraints.HodgeClassData :=
  ⟨sampleConfig⟩

end Tests.NonVacuity
