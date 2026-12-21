# Live State — P vs NP Problem

- **Problem:** P vs NP Problem (Clay Millennium Prize Problem)
- **Category:** `custom-spec` (zipper-tape `DTM` over `List Bool`)
- **Specification Status:** `[SPEC_DRAFT]` (concrete `DTM`, `InP`, `InNP`, `PEqualsNP`, `PNeqNP` implemented and audited; pending Mathlib `TM2` equivalence check)
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[millennium-overview]]`)

## Proved Ground Results (Kernel-Verified, Zero Warnings)
- `Theory.Ground.Basic`: `polyBound_const`, `polyBound_id`, `polyBound_add`, `univLang_inP`, `emptyLang_inP`, `univLang_inNP`
- `Theory.Ground.PSubsetNP`: `TapeEquiv`, `moveTape_equiv`, `verifierDTM`, `decoder_reaches_start`, **`p_subset_np` (`InP L → InNP L`)**
- `Theory.Ground.Reductions`: `polyBound_mono`, `polyBound_mul`, `polyBound_pow`, `polyBound_comp`, `computesInTime_output_length`, `composeDTM`, `polyReduces_refl`, `polyReduces_trans`, **`polyReduces_closed_inP` (`L₁ ≤_p L₂ → InP L₂ → InP L₁`)**, `NPComplete`, **`npComplete_inP_implies_PEqualsNP`**, `pNeqNP_implies_npComplete_not_inP`
- `Theory.Ground.SAT`: `Literal`, `Clause`, `CNF`, `Is3CNF`, `evalLit`/`evalClause`/`evalCNF`, `Satisfiable`, `Satisfiable3CNF`, `satisfiable_iff_fin_assignment`, Tseitin clause splitting (`splitClause`, `to3CNF`, `to3CNF_is3CNF`, **`to3CNF_equisat`**), prefix-free binary encoding (`encodeCNF`, `decodeCNF`, **`decodeCNF_encodeCNF`**, `encodeCNF_injective`), `ThreeSATLang`, and concrete sat/unsat examples (`sampleSat3CNF_in_ThreeSATLang`, `sampleUnsat3CNF_not_in_ThreeSATLang`)
- `Theory.Ground.SymDTM`: 8-symbol `Sym`/`SymDTM`, 3-bit `symCode`/`decodeSym` (`decodeSym_symCode`), 13-state quadratic preamble (`preamble_reaches_start`), 46-micro-state `≤ 7×` step simulator (`simulate_one_step`, `simulate_steps`), `compileSymDTM_halted_equiv`, **`symDTM_inP`**, **`symDTM_inNP`**
- `Theory.Ground.SATVerifier`: 126-state 8-symbol `satVerifier`, Phase 0 separator rewind, unary witness shuttle (`run_eval_nat`), clause/CNF verifier (`run_clause_tag`, `run_cnf_tag`), quadratic bound (`satVerifierTime_poly`), `satVerifier_correct`, **`threeSAT_inNP` (`InNP ThreeSATLang`)**
- `Theory.Ground.CookLevinTableau`: shifted tape-index semantics (`zipperCell`, `zipperCell_moveTape`, `runWithPos`), `tableauCNF`, `tableau3CNF` (`tableau3CNF_is3CNF`), **`tableau3CNF_equisat`**, **`cook_levin_semantic`**
- `Theory.Barriers.Circuits`: straight-line Boolean circuits (`Gate`, `Circuit`, `evalCircuit`, `InPPoly`), monotonic `CBuilder` combinators, `dtmCircuit` (`dtmCircuit_size_le`, `dtmCircuit_eval`), **`p_subset_ppoly` (`InP L → InPPoly L`)**
- `Obstructions.Sharpness`: `zero_step_ignores_input`
- `Obstructions.Relativization`: `OracleDTM`, `InPOracle`, `InNPOracle`, `PEqNPOracle`, `runOracle_agree`, `decodeOracleDTM_encodeOracleDTM`, `enumTriple_surj`, `bgsLang_inNPOracle`, **`exists_oracle_P_neq_NP`**, `univOracle_encQuery`, `padDecider_spec`, **`exists_oracle_P_eq_NP`**, **`baker_gill_solovay`**
- `Obstructions.NaturalProofs`: `allTruthTables`, `countProp`, `IsLarge`, `IsPConstructive`, `IsCircuitConstructive`, `isPConstructive_implies_circuitConstructive`, `IsUsefulAgainstPPoly`, `fixSeed` (`fixSeed_size`, `fixSeed_eval`), `PolyPRF`, **`razborov_rudich_barrier`**, **`razborov_rudich_p_constructive`**, `constTrueProp_large_and_constructive`
- `Obstructions.Algebrization`: `embedBool`, `eqTerm`/`eqProd`, `mleEval` (`mleEval_boolean`, `mleEval_disjoint_or`), `encAlgQuery`/`decAlgQuery`, `mleOracle` (`mleOracle_bool`, `mleOracle_alg`), `prefixFalseDTM` (`inPOracle_of_embed_false`, `inNPOracle_of_embed_false`), **`exists_alg_collapse`**, **`exists_alg_separation`**, **`algebrization_barrier`**
- `Theory.Frontier.ResolutionPHP`: `TreeRes`, `TreeResRefutation`, `TreeRes.leaves`/`TreeRes.size`, `treeRes_derives_sound`, **`treeRes_sound`**, `phpCNF`, `phpCNF_size_le`, **`phpCNF_unsat`**, `php1_refutation`, eager-matching adversary (`AdvState`, `ValidState`, `treeRes_php_leaves_ge`), **`treeRes_php_lower_bound`** (`2 ^ (n / 2) ≤ π.leaves ∧ 2 ^ (n / 2 + 1) - 1 ≤ π.size`)
- `Theory.Frontier.CircuitLowerBounds`: `allBoolLists`, `bitstringIdx`, `exists_mem_not_mem_of_nodup_lt`, `allNormGates`, `allNormCircuits`, `normCircuit` (`evalCircuit_normCircuit`), **`shannon_counting`**, **`shannon_exponential_lower_bound`** (`∀ n ≥ 5, ∃ f, ∀ C, 2 ^ n / (4 * n) < circuitSize C`), `parityBits`, `flipBit`, `Term`/`DNF`, **`parity_dnf_lower_bound`** (`2 ^ (n - 1) ≤ d.length`), `dualDNF`, **`parity_cnf_lower_bound`** (`2 ^ (n - 1) ≤ φ.length`)
- `Theory.Frontier.BSWWidthSize`: `clauseWidth`, `cnfWidth`, `DagDer`, `DagResRefutation`, **`dagRes_sound`**, `treeRes_to_dagRes`, `restrictCNF`, `dagDer_restrict`, `dagDer_addLit`, `dagDer_of_unit_and_restrict`, `project_dagRes_vars`, **`bsw_dag_size_width`**, **`bsw_dag_size_lower_bound`**, **`bsw_dag_exp_lower_bound`** (`2 ^ q ≤ π.size`), **`bsw_tree_size_width`**, **`bsw_tree_size_lower_bound`** (`2 ^ d ≤ π.leaves`)
- `Theory.Frontier.DAGResolutionLowerBound`: `FinGraph`, `incidentEdges`, `parityCNF` (`evalCNF_parityCNF`, `parityCNF_width_le`), `tseitinCNF` (`evalCNF_tseitinCNF`, **`tseitinCNF_unsat`**), `boundaryEdges`, `IsConnected`, `flipEdge`, **`satSubset_of_proper`**, `HasWitness`, **`tseitin_dag_width_lower_bound`**, **`tseitin_dag_exp_lower_bound`**, **`tseitin_tree_exp_lower_bound`**, `completeGraph` (`completeEdges_length`, `completeGraph_deg_le`, `completeGraph_boundary_ge`, `completeGraph_connected`), **`completeGraph_tseitin_dag_exp_lower_bound`** (`2 ^ ((n / 3) ^ 2 / 52) ≤ π.size` for `n ≥ 21`), `triangleTseitin_unsat`
- `Theory.Frontier.TimeHierarchy`: `ExpBound`, `InEXP`, `expBound_const`/`expBound_of_polyBound`/`expBound_add`/`expBound_mul`, **`p_subset_exp`**, **`symDTM_inEXP`**, `flipDTM` (`haltsIn_flipDTM`, `acceptsIn_flipDTM_iff`, **`inP_compl`**, **`inEXP_compl`**), `haltsIn_mono`, `encodeDTM`/`decodeDTM` (**`decodeDTM_encodeDTM`**, `enumDTMTriple_surj`), `encPrefixedDTM`/`decPrefixedDTM` (`decPrefixedDTM_encPrefixedDTM`), `diagLang`, **`diagLang_not_inP`** (unconditional), `UniversalDTMSimulator`, `diagLang_inEXP_of_universal`, **`p_ssubset_exp_of_universal`**, **`hartmanis_stearns_abstract`**

## Active Roadmap (Next Milestones)
1. ~~**Verify baseline build:**~~ Done (`./scripts/audit.sh` passed).
2. ~~**Prove `P ⊆ NP`:**~~ Done (`src/Theory/Ground/PSubsetNP.lean`).
3. ~~**Formalize `PolyBound` closure, Karp reductions (`≤_p`), and NP-completeness:**~~ Done (`src/Theory/Ground/Reductions.lean`).
4. ~~**Formalize `3-SAT` and prove `3-SAT ∈ NP`:**~~ Done (`SAT.lean`, `SymDTM.lean`, `SATVerifier.lean`).
5. **Phase 1 Completion (Cook–Levin):**
   - ~~**5a. Computation tableau & semantic reduction (`cook_levin_semantic`):**~~ Done (`src/Theory/Ground/CookLevinTableau.lean`, commit `cef344e`).
   - **5b (Parked until after Phase 3):** Explicit `PolyComputable` DTM emitter for `x ↦ encodeCNF (tableau3CNF ...)` to obtain syntactic `NPComplete ThreeSATLang`.
6. ~~**Phase 2 (Barriers & Circuit Complexity — COMPLETE):**~~
   - ~~**6a. Boolean Circuits & `P ⊆ P/poly` (`src/Theory/Barriers/Circuits.lean`):**~~ Done (commit `7b42d5e`, zero warnings).
   - ~~**6b. Oracle DTMs & Baker–Gill–Solovay Relativization (`src/Obstructions/Relativization.lean`):**~~ Done (commit `2b4a0ce`).
   - ~~**6c-1. Natural Proofs (`src/Obstructions/NaturalProofs.lean`):**~~ Done (commit `2689d93`, zero warnings).
   - ~~**6c-2. Algebrization (`src/Obstructions/Algebrization.lean`):**~~ Done (commit `013c8a3`, zero warnings).
7. ~~**Phase 3 (Modern Frontier / Unconditional Lower Bounds — COMPLETE):**~~
   - ~~**7a. Proof Complexity — Tree-Like Resolution & `PHP_n` Lower Bound (`src/Theory/Frontier/ResolutionPHP.lean`):**~~ Done (commit `84f17de`, zero warnings).
   - ~~**7b. Unconditional Circuit Lower Bounds — Shannon Counting & `PARITY_n` Depth-2 DNF/CNF (`src/Theory/Frontier/CircuitLowerBounds.lean`):**~~ Done (commit `36b75cc`, zero warnings).
   - ~~**7c. General (DAG) Resolution & Ben-Sasson–Wigderson Size–Width Trade-off (`src/Theory/Frontier/BSWWidthSize.lean`):**~~ Done (commit `694bd14`, zero warnings).
   - ~~**7d. End-to-End Unconditional Exponential General DAG Resolution Lower Bound (`src/Theory/Frontier/DAGResolutionLowerBound.lean`):**~~ Done (commit `eb955a5`, zero warnings).
   - ~~**7e. Deterministic Time Hierarchy Foundations (`src/Theory/Frontier/TimeHierarchy.lean`):**~~ Done (commit `c79d2a0`, zero warnings; `P ⊆ EXP`, complement closure, unconditional `diagLang ∉ P`, and modular `p_ssubset_exp_of_universal`).
8. **Phase 4 & Parked Constructions:**
   - **Phase 4 (Next):** Linter warning cleanup in `SATVerifier.lean`, `CookLevinTableau.lean`, and `Relativization.lean` for a 100% zero-warning build.
   - **Parked Constructions:** Syntactic `PolyComputable` DTM emitter for `NPComplete ThreeSATLang` (**Milestone 5b**) and explicit single-tape `UniversalDTMSimulator` instantiation.

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.main_obligation` (`PNeqNP`)

## Next Concrete Step
1. Run **Phase 4** linter warning cleanup (`SATVerifier.lean`, `CookLevinTableau.lean`, `Relativization.lean`) or tackle parked **Milestone 5b** (`NPComplete ThreeSATLang`).
