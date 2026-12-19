import Core.Constraints

/-!
# Auxiliary Conjectures

Declare unproven intermediate conjectures as `Prop` fields inside a structure
(never as global `axiom` declarations).

Workflow:
- Downstream modules take `(hC : OpenConjectures)` explicitly so the compiler
  tracks exact assumption dependencies.
- As each conjecture is proved in `Theory/`, discharge its field in
  `Theory/Development/MainStep.lean` and remove it from open obligations.
-/

namespace Assumptions.Conjectures

/-- Unproved auxiliary conjectures required by conditional reductions. -/
structure OpenConjectures : Prop where
  /-- Example auxiliary conjecture: half of any admissible input is at least 2. -/
  half_ge_two : ∀ c : Core.Constraints.AdmissibleConfig, 2 ≤ c.n / 2

end Assumptions.Conjectures
