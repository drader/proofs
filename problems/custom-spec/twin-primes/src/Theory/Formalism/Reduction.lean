import Statements
import Assumptions.Conjectures

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  hC.twin_primes_obligation

end Theory.Formalism.Reduction
