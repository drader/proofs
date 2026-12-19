import Core.Constraints

namespace Theory.Ground.Basic

theorem exponent_pos (p : Core.Constraints.FLTParams) : 0 < p.n := by
  have h := p.ge_three
  omega

end Theory.Ground.Basic
