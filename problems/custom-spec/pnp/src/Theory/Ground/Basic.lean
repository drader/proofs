import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (P vs NP Problem)
-/

namespace Theory.Ground.Basic

theorem admissible_pos (x : Core.Constraints.ComplexityModel) :
    0 < x.obj.tag :=
  x.admissible

end Theory.Ground.Basic
