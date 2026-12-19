import Statements
import Assumptions.Conjectures

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.grh_obligation

end Theory.Formalism.Reduction
