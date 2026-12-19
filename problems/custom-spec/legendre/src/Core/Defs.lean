import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions — Legendre's Conjecture
-/

namespace Core.Defs

/-- There exists a prime strictly between `n^2` and `(n + 1)^2`. -/
def HasPrimeBetweenSquares (n : Nat) : Prop :=
  ∃ p : Nat, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ Nat.Prime p

end Core.Defs
