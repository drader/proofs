import Core.Defs

/-!
# Constraints — Yang–Mills Existence and Mass Gap (`[SPEC_DRAFT]`)

Draft Wightman / Osterwalder–Schrader QFT axiom constraints on R^4 — [SPEC_DRAFT].
Every constraint structure defined here MUST have a concrete witness in
`Tests/NonVacuity.lean`.
-/

namespace Core.Constraints

/-- Draft Wightman / Osterwalder–Schrader QFT axiom constraints on R^4 — [SPEC_DRAFT]. -/
structure YangMillsAxiomsData where
  obj : Core.Defs.CompactSimpleGaugeGroup
  /-- Placeholder admissibility constraint (replace with exact Clay hypotheses). -/
  admissible : 0 < obj.tag

end Core.Constraints
