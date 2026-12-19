import Statements
import Assumptions.Conjectures
import Theory.Formalism.Reduction

/-!
# Supplements — Main Proof Glue (Navier–Stokes Existence and Smoothness)
-/

namespace Supplements.MainGlue

theorem mainConditionalTerm
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  Theory.Formalism.Reduction.main_of_assumptions hC

end Supplements.MainGlue
