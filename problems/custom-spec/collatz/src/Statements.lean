import Core.Constraints

/-!
# Locked Target Statement — Collatz Conjecture

Exact formalization of the Collatz (3n + 1) conjecture:
every positive natural number eventually reaches `1` under iteration of `collatzStep`.
-/

namespace Statements

/-- Locked main theorem statement (Collatz Conjecture). -/
def MainStatement : Prop :=
  ∀ x : Core.Constraints.PositiveNat,
    ∃ k : Nat, Core.Defs.collatzIter k x.n = 1

end Statements
