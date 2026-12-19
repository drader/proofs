import Core.Constraints

/-!
# Locked Target Statements

This file defines the immutable target propositions of the project.
Rules:
1. Keep this file minimal so `lake build Statements` compiles in seconds and
   independent reviewers (or `comparator`) can audit the exact claim easily.
2. If the theorem statement already exists in Mathlib (e.g., `RiemannHypothesis`),
   import ONLY `Mathlib` here and reference Mathlib's definition directly.
3. Never import `Theory`, `Assumptions`, `Obstructions`, or `Supplements` here.
-/

namespace Statements

/-- Locked main theorem statement. -/
def MainStatement : Prop :=
  ∀ c : Core.Constraints.AdmissibleConfig,
    ∃ k : Nat, c.n = 2 * k ∧ 2 ≤ k

end Statements
