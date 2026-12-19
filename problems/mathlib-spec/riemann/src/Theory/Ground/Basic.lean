import Core.Constraints

/-!
# Ground Theory — Basic Lemmas (Riemann Hypothesis)
-/

namespace Theory.Ground.Basic

theorem critical_strip_bounds (p : Core.Constraints.CriticalStripPoint) :
    0 < p.s.re ∧ p.s.re < 1 :=
  ⟨p.re_pos, p.re_lt_one⟩

end Theory.Ground.Basic
