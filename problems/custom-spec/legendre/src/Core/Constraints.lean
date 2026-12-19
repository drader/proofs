import Core.Defs

namespace Core.Constraints

/-- Strictly positive natural number `n ≥ 1`. -/
structure PositiveNat where
  n : Nat
  pos : 0 < n

end Core.Constraints
