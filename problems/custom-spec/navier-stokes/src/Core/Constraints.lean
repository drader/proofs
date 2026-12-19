import Core.Defs

/-!
# Constraints — Navier–Stokes Existence and Smoothness (`[SPEC_DRAFT]`)

Draft initial-data and viscosity constraints (`nu > 0`, smooth divergence-free initial data) — [SPEC_DRAFT].
Every constraint structure defined here MUST have a concrete witness in
`Tests/NonVacuity.lean`.
-/

namespace Core.Constraints

/-- Draft initial-data and viscosity constraints (`nu > 0`, smooth divergence-free initial data) — [SPEC_DRAFT]. -/
structure NavierStokesData where
  obj : Core.Defs.VelocityFieldSpec
  /-- Placeholder admissibility constraint (replace with exact Clay hypotheses). -/
  admissible : 0 < obj.tag

end Core.Constraints
