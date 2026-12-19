import Core.Defs

namespace Core.Constraints

/-- Even natural number greater than or equal to 4. -/
structure EvenGeFour where
  n : Nat
  ge_four : 4 ≤ n
  is_even : 2 ∣ n

end Core.Constraints
