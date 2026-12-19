import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions — Goldbach's Conjecture
-/

namespace Core.Defs

/-- `n` can be written as the sum of two prime numbers. -/
def IsSumOfTwoPrimes (n : Nat) : Prop :=
  ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

end Core.Defs
