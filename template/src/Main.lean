import Statements
import Supplements.MainGlue

/-!
# Main Entry Point

Minimal top-level export binding each locked proposition in `Statements`
to its completed proof term in `Supplements.MainGlue`.
-/

namespace Main

theorem main_theorem : Statements.MainStatement :=
  Supplements.MainGlue.mainTheoremTerm

end Main
