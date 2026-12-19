import Core.Defs

/-!
# Constraints — Critical Strip Domain

Domain constraints for studying non-trivial zeros of `riemannZeta`.
-/

namespace Core.Constraints

/-- A point in the open critical strip `0 < Re(s) < 1`. -/
structure CriticalStripPoint where
  s : Complex
  re_pos : 0 < s.re
  re_lt_one : s.re < 1

end Core.Constraints
