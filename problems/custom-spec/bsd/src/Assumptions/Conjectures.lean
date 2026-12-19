import Statements

/-!
# Auxiliary Conjectures — Birch and Swinnerton-Dyer Conjecture

Stage unproven intermediate conjectures as `Prop` fields (never `axiom`).
-/

namespace Assumptions.Conjectures

structure OpenConjectures : Prop where
  /-- Top-level open obligation to be decomposed into intermediate conjectures. -/
  main_obligation : Statements.MainStatement

end Assumptions.Conjectures
