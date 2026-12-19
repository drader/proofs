import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (Hodge Conjecture)
-/

namespace Theory.Ground.Basic

theorem admissible_pos (x : Core.Constraints.HodgeClassData) :
    0 < x.obj.tag :=
  x.admissible

end Theory.Ground.Basic
