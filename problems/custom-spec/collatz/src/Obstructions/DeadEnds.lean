import Core.Constraints

/-!
# Obstructions — Dead Ends (Collatz Conjecture)

Formalizes naive or refuted intermediate claims so they are never retried.
-/

namespace Obstructions.DeadEnds

/-- Naive monotonicity fails: `collatzStep 3 = 10`, which is not `< 3`. -/
theorem naive_single_step_descent_fails :
    ¬ (∀ x : Core.Constraints.PositiveNat, x.n ≠ 1 → Core.Defs.collatzStep x.n < x.n) := by
  intro h
  have h3 := h ⟨3, by decide⟩ (by decide)
  have hv : Core.Defs.collatzStep 3 = 10 := by decide
  rw [hv] at h3
  omega

end Obstructions.DeadEnds
