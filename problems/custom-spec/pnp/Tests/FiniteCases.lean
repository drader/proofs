import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions
import Theory.Ground.SAT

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

-- Concrete checks for CNF-SAT / 3-SAT encoding, evaluation, and clause splitting
#guard Theory.Ground.SAT.decodeCNF
  (Theory.Ground.SAT.encodeCNF Theory.Ground.SAT.sampleSat3CNF) ==
  some Theory.Ground.SAT.sampleSat3CNF
#guard Theory.Ground.SAT.evalCNF Theory.Ground.SAT.sampleSat3CNF (fun _ => true) == true
#guard Theory.Ground.SAT.evalCNF Theory.Ground.SAT.sampleUnsat3CNF (fun _ => true) == false
#guard (Theory.Ground.SAT.to3CNF
  [[Theory.Ground.SAT.Literal.mk 0 false,
    Theory.Ground.SAT.Literal.mk 1 false,
    Theory.Ground.SAT.Literal.mk 2 false,
    Theory.Ground.SAT.Literal.mk 3 false]]).all (fun c => c.length ≤ 3) == true

end Tests.FiniteCases
