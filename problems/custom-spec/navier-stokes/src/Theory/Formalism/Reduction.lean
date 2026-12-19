import Statements
import Assumptions.Conjectures

/-!
# Formalism — Conditional Reduction (Navier–Stokes Existence and Smoothness)
-/

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.main_obligation

end Theory.Formalism.Reduction
