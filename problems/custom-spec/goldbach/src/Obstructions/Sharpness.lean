import Core.Defs

/-!
# Obstructions — Boundary Sharpness (Goldbach's Conjecture)

Shows `4 ≤ n` is sharp: the even number `2` cannot be written as the sum of two primes.
-/

namespace Obstructions.Sharpness

theorem two_not_sum_of_two_primes : ¬ Core.Defs.IsSumOfTwoPrimes 2 := by
  rintro ⟨p, q, hp, hq, hsum⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  omega

end Obstructions.Sharpness
