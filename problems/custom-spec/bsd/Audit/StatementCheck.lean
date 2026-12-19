import Statements
import Assumptions.Conjectures
import Main

/-!
# Audit — Statement Interface Verification (Birch and Swinnerton-Dyer Conjecture)
-/

namespace Audit.StatementCheck

example : Assumptions.Conjectures.OpenConjectures → Statements.MainStatement :=
  Main.main_theorem_conditional

end Audit.StatementCheck
