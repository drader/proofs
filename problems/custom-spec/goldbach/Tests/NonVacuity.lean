import Core.Constraints

namespace Tests.NonVacuity

def even4 : Core.Constraints.EvenGeFour := ⟨4, by decide, ⟨2, rfl⟩⟩
def even6 : Core.Constraints.EvenGeFour := ⟨6, by decide, ⟨3, rfl⟩⟩

theorem domain_nonempty : Nonempty Core.Constraints.EvenGeFour :=
  ⟨even4⟩

end Tests.NonVacuity
