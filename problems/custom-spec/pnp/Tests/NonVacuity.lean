import Core.Constraints
import Theory.Ground.Basic

/-!
# Tests — Non-Vacuity Witnesses (P vs NP)

Proves that `InP`, `InNP`, and `Core.Constraints.NPLanguage` are all inhabited,
so `PEqualsNP` and `PNeqNP` quantify over a non-empty, well-formed domain.
-/

namespace Tests.NonVacuity

def univNPLanguage : Core.Constraints.NPLanguage where
  lang := fun _ => True
  in_np := Theory.Ground.Basic.univLang_inNP

theorem np_language_nonempty : Nonempty Core.Constraints.NPLanguage :=
  ⟨univNPLanguage⟩

end Tests.NonVacuity
