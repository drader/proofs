import Core.Defs

/-!
# Constraints — Positive Natural Numbers

The Collatz conjecture applies to strictly positive natural numbers (`n ≥ 1`).
Necessity of `0 < n` is proved in `Obstructions/Sharpness.lean`.
-/

namespace Core.Constraints

/-- Strictly positive natural number input for the Collatz map. -/
structure PositiveNat where
  n : Nat
  pos : 0 < n

end Core.Constraints
