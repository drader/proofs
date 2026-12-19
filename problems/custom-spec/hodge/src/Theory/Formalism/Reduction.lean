import Statements
import Assumptions.Conjectures

/-!
# Formalism — Conditional Reduction (Hodge Conjecture)
-/

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.main_obligation

end Theory.Formalism.Reduction
