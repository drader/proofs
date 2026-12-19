import Core.Constraints

/-!
# Locked Target Statement — Goldbach's Conjecture

Every even integer `n ≥ 4` is the sum of two primes.
-/

namespace Statements

def MainStatement : Prop :=
  ∀ x : Core.Constraints.EvenGeFour, Core.Defs.IsSumOfTwoPrimes x.n

end Statements
