import Core.Defs

/-!
# Constraints — P vs NP Problem (`[SPEC_DRAFT]`)

Draft computational model constraints (polynomial-time verifiers and deciders) — [SPEC_DRAFT].
Every constraint structure defined here MUST have a concrete witness in
`Tests/NonVacuity.lean`.
-/

namespace Core.Constraints

/-- Draft computational model constraints (polynomial-time verifiers and deciders) — [SPEC_DRAFT]. -/
structure ComplexityModel where
  obj : Core.Defs.DecisionProblem
  /-- Placeholder admissibility constraint (replace with exact Clay hypotheses). -/
  admissible : 0 < obj.tag

end Core.Constraints
