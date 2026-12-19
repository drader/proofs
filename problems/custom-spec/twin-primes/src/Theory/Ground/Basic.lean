import Core.Defs

namespace Theory.Ground.Basic

theorem three_is_twin_prime : Core.Defs.IsTwinPrime 3 :=
  ⟨by decide, by decide⟩

theorem five_is_twin_prime : Core.Defs.IsTwinPrime 5 :=
  ⟨by decide, by decide⟩

end Theory.Ground.Basic
