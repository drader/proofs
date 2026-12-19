import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Yang–Mills Existence and Mass Gap)
-/

namespace Tests.NonVacuity

def sampleConfig : Core.Constraints.YangMillsAxiomsData where
  obj := ⟨1⟩
  admissible := by decide

theorem constraints_nonempty : Nonempty Core.Constraints.YangMillsAxiomsData :=
  ⟨sampleConfig⟩

end Tests.NonVacuity
