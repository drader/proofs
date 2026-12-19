import Statements
import Main

/-!
# Audit — Statement Interface Verification

Confirms that `Main.main_theorem` matches the exact locked type declared in
`Statements.MainStatement` without any silent weakening or coercion.
-/

namespace Audit.StatementCheck

example : Statements.MainStatement := Main.main_theorem

end Audit.StatementCheck
