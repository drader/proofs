import Statements
import Assumptions.Conjectures

/-!
# Formalism — Conditional Reduction (Riemann Hypothesis)
-/

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.rh_obligation

end Theory.Formalism.Reduction
