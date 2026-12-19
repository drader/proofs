import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (Navier–Stokes Existence and Smoothness)
-/

namespace Theory.Ground.Basic

theorem admissible_pos (x : Core.Constraints.NavierStokesData) :
    0 < x.obj.tag :=
  x.admissible

end Theory.Ground.Basic
