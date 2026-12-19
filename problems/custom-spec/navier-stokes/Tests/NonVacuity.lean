import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Navier–Stokes Existence and Smoothness)
-/

namespace Tests.NonVacuity

def sampleConfig : Core.Constraints.NavierStokesData where
  obj := ⟨1⟩
  admissible := by decide

theorem constraints_nonempty : Nonempty Core.Constraints.NavierStokesData :=
  ⟨sampleConfig⟩

end Tests.NonVacuity
