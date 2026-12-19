import Mathlib.NumberTheory.FLT.Basic

/-!
# Obstructions — Boundary Sharpness (Fermat's Last Theorem)

Shows `n ≥ 3` is sharp: at `n = 2`, the Pythagorean triple `(3, 4, 5)` satisfies `3^2 + 4^2 = 5^2`.
-/

namespace Obstructions.Sharpness

theorem exponent_two_has_solution :
    ∃ a b c : Nat, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 :=
  ⟨3, 4, 5, by decide, by decide, by decide, by decide⟩

end Obstructions.Sharpness
