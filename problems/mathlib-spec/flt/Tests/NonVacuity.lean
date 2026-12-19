import Core.Constraints

namespace Tests.NonVacuity

def exp3 : Core.Constraints.FLTParams := ⟨3, by decide⟩
def exp4 : Core.Constraints.FLTParams := ⟨4, by decide⟩

theorem params_nonempty : Nonempty Core.Constraints.FLTParams :=
  ⟨exp3⟩

end Tests.NonVacuity
