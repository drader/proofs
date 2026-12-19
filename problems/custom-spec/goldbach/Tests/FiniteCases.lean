import Core.Defs

namespace Tests.FiniteCases

example : Core.Defs.IsSumOfTwoPrimes 8 := ⟨3, 5, by decide, by decide, rfl⟩
example : Core.Defs.IsSumOfTwoPrimes 10 := ⟨3, 7, by decide, by decide, rfl⟩
example : Core.Defs.IsSumOfTwoPrimes 12 := ⟨5, 7, by decide, by decide, rfl⟩

end Tests.FiniteCases
