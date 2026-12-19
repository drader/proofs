import Core.Defs

namespace Tests.FiniteCases

example : Core.Defs.HasPrimeBetweenSquares 3 := ⟨11, by decide, by decide, by decide⟩
example : Core.Defs.HasPrimeBetweenSquares 4 := ⟨17, by decide, by decide, by decide⟩

end Tests.FiniteCases
