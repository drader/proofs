import Core.Defs

/-!
# Obstructions — Boundary Sharpness (Collatz Conjecture)

Proves that `0 < n` is strictly necessary: `0` is a fixed point of `collatzStep`
and therefore never reaches `1`.
-/

namespace Obstructions.Sharpness

theorem collatzIter_zero_fixed (k : Nat) : Core.Defs.collatzIter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Core.Defs.collatzIter k (Core.Defs.collatzStep 0) = 0
    have h0 : Core.Defs.collatzStep 0 = 0 := by decide
    rw [h0]
    exact ih

theorem zero_never_reaches_one : ¬ ∃ k : Nat, Core.Defs.collatzIter k 0 = 1 := by
  rintro ⟨k, hk⟩
  rw [collatzIter_zero_fixed k] at hk
  omega

end Obstructions.Sharpness
