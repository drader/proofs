import Statements
import Assumptions.Conjectures
import Supplements.MainGlue

namespace Main

theorem main_theorem_conditional
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  Supplements.MainGlue.mainConditionalTerm hC

end Main
