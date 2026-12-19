import Mathlib.Data.Nat.Prime.Basic

/-!
# Core Definitions — Twin Prime Conjecture
-/

namespace Core.Defs

/-- `p` is the lower member of a twin prime pair `(p, p + 2)`. -/
def IsTwinPrime (p : Nat) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2)

end Core.Defs
