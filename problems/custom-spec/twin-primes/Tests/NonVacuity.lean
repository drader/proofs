import Core.Constraints

namespace Tests.NonVacuity

def bound0 : Core.Constraints.SearchBound := ⟨0⟩
def bound10 : Core.Constraints.SearchBound := ⟨10⟩

theorem bounds_nonempty : Nonempty Core.Constraints.SearchBound :=
  ⟨bound0⟩

end Tests.NonVacuity
