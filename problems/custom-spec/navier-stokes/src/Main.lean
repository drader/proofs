import Statements
import Assumptions.Conjectures
import Supplements.MainGlue

/-!
# Main Entry Point — Navier–Stokes Existence and Smoothness

Exports the conditional theorem until the specification is locked and all
fields in `OpenConjectures` are discharged.
-/

namespace Main

theorem main_theorem_conditional
    (hC : Assumptions.Conjectures.OpenConjectures) :
    Statements.MainStatement :=
  Supplements.MainGlue.mainConditionalTerm hC

end Main
