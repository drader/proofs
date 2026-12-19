import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Birch and Swinnerton-Dyer Conjecture)
-/

namespace Tests.NonVacuity

def sampleConfig : Core.Constraints.BSDCurveData where
  obj := ⟨1⟩
  admissible := by decide

theorem constraints_nonempty : Nonempty Core.Constraints.BSDCurveData :=
  ⟨sampleConfig⟩

end Tests.NonVacuity
