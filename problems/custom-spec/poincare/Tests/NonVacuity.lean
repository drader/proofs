import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Poincaré Conjecture)
-/

namespace Tests.NonVacuity

def sampleConfig : Core.Constraints.SimplyConnected3Manifold where
  obj := ⟨1⟩
  admissible := by decide

theorem constraints_nonempty : Nonempty Core.Constraints.SimplyConnected3Manifold :=
  ⟨sampleConfig⟩

end Tests.NonVacuity
