import Core.Defs
import Tests.NonVacuity

/-!
# Tests — Verified Finite Trajectories (Collatz Conjecture)
-/

namespace Tests.FiniteCases

#guard Core.Defs.collatzIter 0 1 == 1
#guard Core.Defs.collatzIter 7 3 == 1
#guard Core.Defs.collatzIter 111 27 == 1

theorem three_reaches_one : ∃ k : Nat, Core.Defs.collatzIter k 3 = 1 :=
  ⟨7, by decide⟩

end Tests.FiniteCases
