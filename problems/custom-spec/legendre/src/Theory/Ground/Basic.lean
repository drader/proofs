import Core.Defs

namespace Theory.Ground.Basic

theorem legendre_one : Core.Defs.HasPrimeBetweenSquares 1 :=
  ⟨2, by decide, by decide, by decide⟩

theorem legendre_two : Core.Defs.HasPrimeBetweenSquares 2 :=
  ⟨5, by decide, by decide, by decide⟩

end Theory.Ground.Basic
