/-!
# Core Definitions — P vs NP Problem (`[SPEC_DRAFT]`)

Requires formalizing Turing machines (or equivalent polynomial-time models), classes P and NP, and proving non-vacuity of the model.
Replace the draft placeholder types below with vetted Mathlib-backed definitions
before locking `src/Statements.lean`.
-/

namespace Core.Defs

/-- Abstract decision problem (language over bitstrings) — [SPEC_DRAFT]. -/
structure DecisionProblem where
  /-- Draft dimension or complexity parameter (replace with mathematical structure). -/
  tag : Nat

end Core.Defs
