import Statements
import Assumptions.Conjectures

/-!
# Formalism — Conditional Reduction (Collatz Conjecture)
-/

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.collatz_obligation

end Theory.Formalism.Reduction
