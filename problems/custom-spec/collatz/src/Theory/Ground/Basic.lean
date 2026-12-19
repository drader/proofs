import Core.Defs

/-!
# Ground Theory — Basic Lemmas (Collatz Conjecture)
-/

namespace Theory.Ground.Basic

theorem collatzIter_zero (n : Nat) : Core.Defs.collatzIter 0 n = n :=
  rfl

theorem collatzIter_succ (k n : Nat) :
    Core.Defs.collatzIter (k + 1) n = Core.Defs.collatzIter k (Core.Defs.collatzStep n) :=
  rfl

theorem collatzStep_one : Core.Defs.collatzStep 1 = 4 := by
  decide

end Theory.Ground.Basic
