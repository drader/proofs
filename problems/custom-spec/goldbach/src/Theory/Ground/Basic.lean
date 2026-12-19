import Core.Defs

namespace Theory.Ground.Basic

theorem four_is_sum_of_two_primes : Core.Defs.IsSumOfTwoPrimes 4 :=
  ⟨2, 2, by decide, by decide, rfl⟩

theorem six_is_sum_of_two_primes : Core.Defs.IsSumOfTwoPrimes 6 :=
  ⟨3, 3, by decide, by decide, rfl⟩

end Theory.Ground.Basic
