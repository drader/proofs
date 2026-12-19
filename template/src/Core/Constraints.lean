import Core.Defs

/-!
# Constraints and Boundary Conditions

Collect all problem hypotheses, domain restrictions, and boundary conditions
into explicit structures rather than scattering loose hypotheses across lemmas.

Every constraint bundle defined here MUST be accompanied by a concrete witness
in `Tests/NonVacuity.lean` to prove the hypotheses are not mutually contradictory.
-/

namespace Core.Constraints

/-- Admissible inputs satisfying all problem constraints and bounds. -/
structure AdmissibleConfig where
  /-- Primary parameter. -/
  n : Core.Defs.InputValue
  /-- Lower bound constraint. -/
  lower_bound : 4 ≤ n
  /-- Parity constraint. -/
  is_even : 2 ∣ n

end Core.Constraints
