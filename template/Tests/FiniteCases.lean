import Main
import Tests.NonVacuity

/-!
# Tests — Finite & Computational Regression Checks

Run small-case sanity checks using `#guard` and `decide`.
Never use `native_decide` in production proofs (it introduces `Lean.ofReduceBool`).
-/

namespace Tests.FiniteCases

#guard Tests.NonVacuity.witness4.n ≥ 4
#guard Tests.NonVacuity.witness4.n % 2 == 0
#guard Tests.NonVacuity.witness6.n / 2 ≥ 2

example : ∃ k : Nat, Tests.NonVacuity.witness4.n = 2 * k ∧ 2 ≤ k :=
  Main.main_theorem Tests.NonVacuity.witness4

example : ∃ k : Nat, Tests.NonVacuity.witness6.n = 2 * k ∧ 2 ≤ k :=
  Main.main_theorem Tests.NonVacuity.witness6

end Tests.FiniteCases
