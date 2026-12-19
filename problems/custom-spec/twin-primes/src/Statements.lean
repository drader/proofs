import Core.Constraints

/-!
# Locked Target Statement — Twin Prime Conjecture

There are infinitely many twin prime pairs `(p, p + 2)`.
-/

namespace Statements

def MainStatement : Prop :=
  ∀ b : Core.Constraints.SearchBound, ∃ p : Nat, b.N ≤ p ∧ Core.Defs.IsTwinPrime p

end Statements
