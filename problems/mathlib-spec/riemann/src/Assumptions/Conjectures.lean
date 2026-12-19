import Statements

/-!
# Auxiliary Conjectures — Riemann Hypothesis

Stage unproven intermediate conjectures here as `Prop` fields (never `axiom`).
Replace `rh_obligation` with finer-grained intermediate conjectures as your
proof strategy develops.
-/

namespace Assumptions.Conjectures

structure OpenConjectures : Prop where
  /-- Top-level open obligation to be decomposed into intermediate conjectures. -/
  rh_obligation : Statements.MainStatement

end Assumptions.Conjectures
