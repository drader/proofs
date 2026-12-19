import Statements

/-!
# Auxiliary Conjectures — Collatz Conjecture

Stage unproven intermediate conjectures (e.g., finite stopping time, Syracuse
reduction, or almost-all bounds) as `Prop` fields here rather than `axiom`.
-/

namespace Assumptions.Conjectures

structure OpenConjectures : Prop where
  /-- Top-level open obligation to be decomposed into intermediate conjectures. -/
  collatz_obligation : Statements.MainStatement

end Assumptions.Conjectures
