import Core.Defs

namespace Tests.FiniteCases

example : Core.Defs.IsTwinPrime 11 := ⟨by decide, by decide⟩
example : Core.Defs.IsTwinPrime 17 := ⟨by decide, by decide⟩
example : Core.Defs.IsTwinPrime 29 := ⟨by decide, by decide⟩

end Tests.FiniteCases
