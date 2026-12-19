import Core.Defs

/-!
# Constraints — Birch and Swinnerton-Dyer Conjecture (`[SPEC_DRAFT]`)

Draft elliptic curve data pairing algebraic rank and Hasse–Weil L-function analytic data — [SPEC_DRAFT].
Every constraint structure defined here MUST have a concrete witness in
`Tests/NonVacuity.lean`.
-/

namespace Core.Constraints

/-- Draft elliptic curve data pairing algebraic rank and Hasse–Weil L-function analytic data — [SPEC_DRAFT]. -/
structure BSDCurveData where
  obj : Core.Defs.RationalEllipticCurve
  /-- Placeholder admissibility constraint (replace with exact Clay hypotheses). -/
  admissible : 0 < obj.tag

end Core.Constraints
