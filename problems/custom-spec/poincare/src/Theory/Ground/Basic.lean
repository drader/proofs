import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (Poincaré Conjecture)
-/

namespace Theory.Ground.Basic

theorem admissible_pos (x : Core.Constraints.SimplyConnected3Manifold) :
    0 < x.obj.tag :=
  x.admissible

end Theory.Ground.Basic
