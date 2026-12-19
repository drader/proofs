import Core.Defs

/-!
# Constraints — Fermat's Last Theorem
-/

namespace Core.Constraints

structure FLTParams where
  n : Nat
  ge_three : 3 ≤ n

end Core.Constraints
