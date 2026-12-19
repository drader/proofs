import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (Birch and Swinnerton-Dyer Conjecture)
-/

namespace Theory.Ground.Basic

theorem admissible_pos (x : Core.Constraints.BSDCurveData) :
    0 < x.obj.tag :=
  x.admissible

end Theory.Ground.Basic
