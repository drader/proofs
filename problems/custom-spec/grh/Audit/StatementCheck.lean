import Statements
import Assumptions.Conjectures
import Main

namespace Audit.StatementCheck

example : Assumptions.Conjectures.OpenConjectures → Statements.MainStatement :=
  Main.main_theorem_conditional

end Audit.StatementCheck
