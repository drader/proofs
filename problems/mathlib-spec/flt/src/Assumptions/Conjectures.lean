import Statements

namespace Assumptions.Conjectures

structure OpenConjectures : Prop where
  /-- Top-level obligation to be decomposed (e.g., via Frey curves and modularity). -/
  flt_obligation : Statements.MainStatement

end Assumptions.Conjectures
