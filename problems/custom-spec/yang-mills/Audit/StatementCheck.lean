import Statements
import Assumptions.Conjectures
import Main

/-!
# Audit — Statement Interface Verification (Yang–Mills Existence and Mass Gap)
-/

namespace Audit.StatementCheck

example : Assumptions.Conjectures.OpenConjectures → Statements.MainStatement :=
  Main.main_theorem_conditional

end Audit.StatementCheck
