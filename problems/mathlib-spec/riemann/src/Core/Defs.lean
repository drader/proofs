import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Core Definitions — Riemann Hypothesis

Primary mathematical objects come directly from Mathlib (`riemannZeta`, `RiemannHypothesis`).
Add auxiliary problem-specific definitions here.
-/

namespace Core.Defs

/-- Critical line `Re(s) = 1/2` in the complex plane. -/
def OnCriticalLine (s : Complex) : Prop :=
  s.re = 1 / 2

end Core.Defs
