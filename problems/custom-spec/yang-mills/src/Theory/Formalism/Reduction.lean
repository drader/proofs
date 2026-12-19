import Statements
import Assumptions.Conjectures

/-!
# Formalism — Conditional Reduction (Yang–Mills Existence and Mass Gap)
-/

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.main_obligation

end Theory.Formalism.Reduction
