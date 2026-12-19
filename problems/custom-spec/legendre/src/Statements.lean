import Core.Constraints

/-!
# Locked Target Statement — Legendre's Conjecture

For every positive integer `n ≥ 1`, there is at least one prime strictly between
`n^2` and `(n + 1)^2`.
-/

namespace Statements

def MainStatement : Prop :=
  ∀ x : Core.Constraints.PositiveNat, Core.Defs.HasPrimeBetweenSquares x.n

end Statements
