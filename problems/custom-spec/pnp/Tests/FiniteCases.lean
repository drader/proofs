import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions

/-!
# Tests — Computational Sanity Checks (P vs NP)
-/

namespace Tests.FiniteCases

#guard Core.Defs.acceptsIn Theory.Ground.Basic.acceptAllDTM 0 [true, false, true] == true
#guard Core.Defs.acceptsIn Theory.Ground.Basic.rejectAllDTM 0 [true, false, true] == false
#guard Core.Defs.haltsIn Theory.Ground.Basic.rejectAllDTM 0 [] == true
#guard Core.Defs.encodePair [true, false] [true] == [true, true, false, false, false, true, true]

-- Concrete checks for verifierDTM (P ⊆ NP) decoding encodePair x w
#guard Core.Defs.acceptsIn
  (Theory.Ground.PSubsetNP.verifierDTM Theory.Ground.Basic.acceptAllDTM) 100
  (Core.Defs.encodePair [] [true, false]) == true
#guard Core.Defs.acceptsIn
  (Theory.Ground.PSubsetNP.verifierDTM Theory.Ground.Basic.acceptAllDTM) 100
  (Core.Defs.encodePair [true] [false]) == true
#guard Core.Defs.acceptsIn
  (Theory.Ground.PSubsetNP.verifierDTM Theory.Ground.Basic.acceptAllDTM) 200
  (Core.Defs.encodePair [true, false, true] [true, true]) == true
#guard Core.Defs.acceptsIn
  (Theory.Ground.PSubsetNP.verifierDTM Theory.Ground.Basic.rejectAllDTM) 200
  (Core.Defs.encodePair [true, false, true] [true, true]) == false

-- Concrete checks for composeDTM (Karp reductions)
#guard Core.Defs.acceptsIn
  (Theory.Ground.Reductions.composeDTM Theory.Ground.Reductions.idDTM Theory.Ground.Basic.acceptAllDTM)
  5 [true, false] == true
#guard Core.Defs.acceptsIn
  (Theory.Ground.Reductions.composeDTM Theory.Ground.Reductions.idDTM Theory.Ground.Basic.rejectAllDTM)
  5 [true, false] == false

end Tests.FiniteCases
