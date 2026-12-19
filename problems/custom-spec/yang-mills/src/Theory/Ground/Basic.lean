import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (Yang–Mills Existence and Mass Gap)
-/

namespace Theory.Ground.Basic

theorem admissible_pos (x : Core.Constraints.YangMillsAxiomsData) :
    0 < x.obj.tag :=
  x.admissible

end Theory.Ground.Basic
