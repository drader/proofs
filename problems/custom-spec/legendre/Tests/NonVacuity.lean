import Core.Constraints

namespace Tests.NonVacuity

def one : Core.Constraints.PositiveNat := ⟨1, by decide⟩
def two : Core.Constraints.PositiveNat := ⟨2, by decide⟩

theorem domain_nonempty : Nonempty Core.Constraints.PositiveNat :=
  ⟨one⟩

end Tests.NonVacuity
