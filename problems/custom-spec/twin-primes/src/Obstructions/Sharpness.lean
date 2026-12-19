import Mathlib.Data.Nat.Prime.Basic

/-!
# Obstructions — Boundary Sharpness (Twin Prime Conjecture)

Gap 2 is minimal for infinitely many prime pairs: gap 1 (`p` and `p + 1` both prime)
fails for every `p ≥ 3`.
-/

namespace Obstructions.Sharpness

theorem no_gap_one_primes_ge_three (p : Nat) (hp3 : 3 ≤ p)
    (hp : Nat.Prime p) (hp1 : Nat.Prime (p + 1)) : False := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hdiv : 2 ∣ (p + 1) := by omega
  rcases (Nat.dvd_prime hp1).mp hdiv with h21 | h2eq
  · omega
  · omega

end Obstructions.Sharpness
