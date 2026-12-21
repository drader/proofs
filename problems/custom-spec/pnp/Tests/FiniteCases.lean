import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions
import Theory.Ground.SAT
import Theory.Ground.SymDTM
import Theory.Ground.SATVerifier
import Theory.Ground.CookLevinTableau
import Theory.Barriers.Circuits
import Obstructions.Relativization
import Obstructions.NaturalProofs
import Obstructions.Algebrization
import Theory.Frontier.ResolutionPHP
import Theory.Frontier.CircuitLowerBounds
import Theory.Frontier.BSWWidthSize
import Theory.Frontier.DAGResolutionLowerBound
import Theory.Frontier.TimeHierarchy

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

-- Concrete check for 8-symbol SymDTM compiler (compileSymDTM)
private def symAcceptFirstTrue : Theory.Ground.SymDTM.SymDTM where
  numStates := 3
  start := ⟨0, by decide⟩
  accept := ⟨1, by decide⟩
  reject := ⟨2, by decide⟩
  accept_ne_reject := by decide
  transition := fun _ s =>
    match s with
    | Theory.Ground.SymDTM.Sym.b1 => (⟨1, by decide⟩, s, Core.Defs.Move.stay)
    | _                           => (⟨2, by decide⟩, s, Core.Defs.Move.stay)

#guard Core.Defs.acceptsIn (Theory.Ground.SymDTM.compileSymDTM symAcceptFirstTrue) 200 [true, false] == true
#guard Core.Defs.acceptsIn (Theory.Ground.SymDTM.compileSymDTM symAcceptFirstTrue) 200 [false, true] == false

-- Concrete checks for 8-symbol 3-SAT verifier (satVerifier)
#guard Theory.Ground.SymDTM.symAcceptsIn Theory.Ground.SATVerifier.satVerifier 5000
  (Core.Defs.encodePair (Theory.Ground.SAT.encodeCNF Theory.Ground.SAT.sampleSat3CNF) [true, true, true]) == true
#guard Theory.Ground.SymDTM.symAcceptsIn Theory.Ground.SATVerifier.satVerifier 5000
  (Core.Defs.encodePair (Theory.Ground.SAT.encodeCNF Theory.Ground.SAT.sampleUnsat3CNF) [true]) == false
#guard Theory.Ground.SymDTM.symAcceptsIn Theory.Ground.SATVerifier.satVerifier 5000
  (Core.Defs.encodePair
    (Theory.Ground.SAT.encodeCNF
      [[Theory.Ground.SAT.Literal.mk 0 false,
        Theory.Ground.SAT.Literal.mk 0 false,
        Theory.Ground.SAT.Literal.mk 0 false,
        Theory.Ground.SAT.Literal.mk 0 false]])
    [true]) == false
#guard Theory.Ground.SymDTM.symAcceptsIn Theory.Ground.SATVerifier.satVerifier 500
  (Core.Defs.encodePair (Theory.Ground.SAT.encodeCNF []) []) == true

-- Concrete checks for Cook-Levin tableau CNF & 3-CNF
#guard Theory.Ground.SAT.evalCNF
  (Theory.Ground.CookLevinTableau.tableauCNF Theory.Ground.Basic.acceptAllDTM 2 0 [])
  (Theory.Ground.CookLevinTableau.tableauAssign Theory.Ground.Basic.acceptAllDTM 2 [] []) == true
#guard (Theory.Ground.CookLevinTableau.tableau3CNF Theory.Ground.Basic.acceptAllDTM 2 0 []).all
  (fun c => c.length ≤ 3) == true

-- Concrete checks for DTM-to-circuit compiler (P ⊆ P/poly)
#guard Theory.Barriers.Circuits.evalCircuit
  (Theory.Barriers.Circuits.dtmCircuit Theory.Ground.Basic.acceptAllDTM 2 2)
  [true, false] == true
#guard Theory.Barriers.Circuits.evalCircuit
  (Theory.Barriers.Circuits.dtmCircuit Theory.Ground.Basic.rejectAllDTM 2 2)
  [true, false] == false

-- Concrete checks for Baker–Gill–Solovay relativization primitives
#guard Obstructions.Relativization.decQuery
  (Obstructions.Relativization.encQuery 3 1 2 [true, false] 4) ==
  some (3, 1, 2, [true, false], 4)
#guard Obstructions.Relativization.oracleAcceptsIn
  Obstructions.Relativization.bgsVerifier
  (fun y => y == [true, false]) 200
  (Core.Defs.encodePair [false, false] [true, false]) == true
#guard Obstructions.Relativization.oracleAcceptsIn
  Obstructions.Relativization.bgsVerifier
  (fun y => y == [true, false]) 200
  (Core.Defs.encodePair [false] [true, false]) == false

-- Concrete checks for Razborov–Rudich Natural Proofs primitives
#guard (Obstructions.NaturalProofs.allTruthTables 2).length == 16
#guard Obstructions.NaturalProofs.countProp 2 Obstructions.NaturalProofs.constTrueProp == 16
#guard Theory.Barriers.Circuits.evalCircuit
  (Obstructions.NaturalProofs.fixSeed (m := 1) (n := 1)
    { gates := [Theory.Barriers.Circuits.Gate.and 0 1], output := 2 } [true])
  [true] == true
#guard Theory.Barriers.Circuits.evalCircuit
  (Obstructions.NaturalProofs.fixSeed (m := 1) (n := 1)
    { gates := [Theory.Barriers.Circuits.Gate.and 0 1], output := 2 } [false])
  [true] == false

-- Concrete checks for Aaronson–Wigderson Algebrization primitives
#guard Obstructions.Algebrization.mleEval (fun x => x == [true, false]) 2 5 [1, 0] == 1
#guard Obstructions.Algebrization.mleEval (fun x => x == [true, false]) 2 5 [0, 1] == 0
-- Non-Boolean point (2, 3) mod 5: eqTerm(5,2,true)=2, eqTerm(5,3,false)=3 -> 2*3 mod 5 = 1
#guard Obstructions.Algebrization.mleEval (fun x => x == [true, false]) 2 5 [2, 3] == 1
#guard Obstructions.Algebrization.decAlgQuery
  (Obstructions.Algebrization.encAlgQuery 2 5 [2, 3] 0) == some (2, 5, [2, 3], 0)
#guard Obstructions.Algebrization.mleOracle (fun x => x == [true, false])
  (true :: Obstructions.Algebrization.encAlgQuery 2 5 [2, 3] 0) == true

-- Concrete checks for Proof Complexity: Tree-Like Resolution & PHP_n
#guard (Theory.Frontier.ResolutionPHP.phpCNF 1).length == 3
#guard (Theory.Frontier.ResolutionPHP.phpCNF 2).length == 9
#guard Theory.Frontier.ResolutionPHP.php1_refutation.leaves == 3
#guard Theory.Frontier.ResolutionPHP.php1_refutation.size == 5

-- Concrete checks for Unconditional Circuit Lower Bounds (Shannon & PARITY_n)
#guard (Theory.Frontier.CircuitLowerBounds.allNormGates 2).length == 26
#guard (Theory.Frontier.CircuitLowerBounds.allNormCircuits 1 1).length == 78
#guard Theory.Frontier.CircuitLowerBounds.parityBits [true, false, true, true] == true
#guard Theory.Frontier.CircuitLowerBounds.parityBits
  (Theory.Frontier.CircuitLowerBounds.flipBit [true, false, true, true] 2) == false

-- Concrete checks for General (DAG) Resolution & BSW Size–Width primitives
#guard Theory.Frontier.BSWWidthSize.php1_dag_refutation.size == 5
#guard Theory.Frontier.BSWWidthSize.php1_dag_refutation.width == 2
#guard Theory.Frontier.BSWWidthSize.clauseWidth
  [Theory.Ground.SAT.Literal.mk 0 false,
   Theory.Ground.SAT.Literal.mk 0 false,
   Theory.Ground.SAT.Literal.mk 1 true] == 2
#guard (Theory.Frontier.BSWWidthSize.allLits [0, 1, 2]).length == 6

-- Concrete checks for Tseitin Formulas & General (DAG) Resolution Lower Bound
#guard (Theory.Frontier.DAGResolutionLowerBound.completeGraph 4).edges.length == 6
#guard Theory.Frontier.DAGResolutionLowerBound.triangleTseitin.length == 6
#guard Theory.Frontier.BSWWidthSize.cnfWidth Theory.Frontier.DAGResolutionLowerBound.triangleTseitin == 2
#guard Theory.Frontier.DAGResolutionLowerBound.totalCharge
  Theory.Frontier.DAGResolutionLowerBound.singleOddCharge 5 == true

-- Concrete checks for Deterministic Time Hierarchy (`TimeHierarchy`) primitives
#guard Core.Defs.acceptsIn
  (Theory.Frontier.TimeHierarchy.flipDTM Theory.Ground.Basic.acceptAllDTM) 0 [] == false
#guard Core.Defs.acceptsIn
  (Theory.Frontier.TimeHierarchy.flipDTM Theory.Ground.Basic.rejectAllDTM) 0 [] == true
#guard Core.Defs.acceptsIn
  (Theory.Frontier.TimeHierarchy.decodeDTM 0) 0 [] == false
#guard match Theory.Frontier.TimeHierarchy.decPrefixedDTM
    (Core.Defs.encodePair (Obstructions.Relativization.encUnary 0) [true, false]) with
  | some M => Core.Defs.haltsIn M 0 []
  | none => false

end Tests.FiniteCases
