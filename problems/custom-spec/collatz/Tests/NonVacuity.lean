import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses (Collatz Conjecture)
-/

namespace Tests.NonVacuity

def one : Core.Constraints.PositiveNat := ⟨1, by decide⟩
def three : Core.Constraints.PositiveNat := ⟨3, by decide⟩
def twentySeven : Core.Constraints.PositiveNat := ⟨27, by decide⟩

theorem positive_nat_nonempty : Nonempty Core.Constraints.PositiveNat :=
  ⟨one⟩

end Tests.NonVacuity
