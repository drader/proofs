/-!
# Obstructions — Boundary Sharpness

Prove that each constraint in `Core.Constraints` is genuinely necessary:
dropping or weakening a boundary condition yields a concrete counterexample.
This library is intentionally excluded from `Main`'s import closure.
-/

namespace Obstructions.Sharpness

/-- Lowering the bound from `4 ≤ n` to `2 ≤ n` breaks the conclusion at `n = 2`. -/
theorem lower_bound_is_sharp :
    ∃ n : Nat, 2 ≤ n ∧ (2 ∣ n) ∧ ¬ (∃ k : Nat, n = 2 * k ∧ 2 ≤ k) := by
  refine ⟨2, by decide, ⟨1, rfl⟩, ?_⟩
  rintro ⟨k, hk, hk2⟩
  omega

/-- Dropping the evenness constraint breaks the conclusion at `n = 5`. -/
theorem evenness_is_necessary :
    ∃ n : Nat, 4 ≤ n ∧ ¬ (∃ k : Nat, n = 2 * k ∧ 2 ≤ k) := by
  refine ⟨5, by decide, ?_⟩
  rintro ⟨k, hk, _⟩
  omega

end Obstructions.Sharpness
