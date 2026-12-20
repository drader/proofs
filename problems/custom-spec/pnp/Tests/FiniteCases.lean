import Core.Defs
import Theory.Ground.Basic

/-!
# Tests — Computational Sanity Checks (P vs NP)
-/

namespace Tests.FiniteCases

#guard Core.Defs.acceptsIn Theory.Ground.Basic.acceptAllDTM 0 [true, false, true] == true
#guard Core.Defs.acceptsIn Theory.Ground.Basic.rejectAllDTM 0 [true, false, true] == false
#guard Core.Defs.haltsIn Theory.Ground.Basic.rejectAllDTM 0 [] == true
#guard Core.Defs.encodePair [true, false] [true] == [true, true, false, false, false, true, true]

end Tests.FiniteCases
