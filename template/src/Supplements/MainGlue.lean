import Statements
import Theory.Formalism.Reduction
import Theory.Development.MainStep

/-!
# Supplements — Main Proof Glue

Thin kernel layer that wires the conditional reduction in `Theory.Formalism`
together with the discharged assumptions in `Theory.Development`.
-/

namespace Supplements.MainGlue

theorem mainTheoremTerm : Statements.MainStatement :=
  Theory.Formalism.Reduction.main_of_assumptions
    Theory.Development.MainStep.openConjectures_proved
    Theory.Development.MainStep.openLiterature_proved

end Supplements.MainGlue
