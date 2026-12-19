import Statements
import Assumptions.Conjectures
import Theory.Formalism.Reduction

/-!
# Supplements — Main Proof Glue (Yang–Mills Existence and Mass Gap)
-/

namespace Supplements.MainGlue

theorem mainConditionalTerm
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  Theory.Formalism.Reduction.main_of_assumptions hC

end Supplements.MainGlue
