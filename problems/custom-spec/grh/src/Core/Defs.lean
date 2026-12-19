import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Core Definitions — Generalized Riemann Hypothesis (Dirichlet L-functions)

Uses Mathlib's `DirichletCharacter.LFunction` directly.
-/

namespace Core.Defs

/-- Critical line `Re(s) = 1/2`. -/
def OnCriticalLine (s : Complex) : Prop :=
  s.re = 1 / 2

end Core.Defs
