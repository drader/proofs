# Wiki Index — P vs NP

Content-oriented catalog of all compiled knowledge pages in `problems/custom-spec/pnp/`.

## Live State & Logs
- [[state]] — Current active strategy, proved ground lemmas, open milestones, and next step.
- [[log]] — Chronological session, ingest, and audit log.

## Concepts (`wiki/concepts/`)
- [[dtm-and-complexity-classes]] — Zipper-tape `DTM`, `PolyBound`, `InP`, `InNP`, `PEqualsNP`/`PNeqNP`, and sharpness baseline.
- [[p-subset-np]] — Observational `TapeEquiv`, 23-state in-place decoder `verifierDTM`, and verified `p_subset_np`.
- [[karp-reductions-and-np-completeness]] — `PolyBound` algebra, `composeDTM`, `PolyReduces` (`≤_p`), and `npComplete_inP_implies_PEqualsNP`.
- [[boolean-satisfiability-and-3sat]] — `CNF`/`3-CNF`, finite witnesses, Tseitin splitting (`to3CNF_equisat`), prefix-free `encodeCNF`/`decodeCNF`, and `ThreeSATLang`.
- [[symdtm-alphabet-compiler]] — 8-symbol `SymDTM` → 3-symbol `DTM` compiler (`compileSymDTM`), quadratic preamble, `≤ 7×` step simulation, and `symDTM_inP`/`symDTM_inNP`.
- [[three-sat-in-np]] — 126-state 8-symbol verifier `satVerifier`, quadratic time bound, and verified `threeSAT_inNP : InNP ThreeSATLang`.
- [[cook-levin-tableau]] — Shifted tape semantics (`zipperCell`, `runWithPos`), `tableau3CNF`, `tableau3CNF_equisat`, and `cook_levin_semantic`.
- [[boolean-circuits-and-ppoly]] — Straight-line Boolean circuits (`Circuit`, `InPPoly`), monotonic `CBuilder` combinators, `dtmCircuit`, and verified `p_subset_ppoly`.
- [[proof-complexity-resolution-php]] — Tree-like Resolution (`TreeRes`, `treeRes_sound`), `phpCNF` (`phpCNF_size_le`, `phpCNF_unsat`), eager-matching adversary, and verified `treeRes_php_lower_bound` (`2^(n/2)`).
- [[unconditional-circuit-lower-bounds]] — Circuit normalization, Shannon's counting lower bound (`shannon_exponential_lower_bound`: `2^n / (4n)`), and explicit `2^(n-1)` depth-2 DNF/CNF lower bounds for `PARITY_n` (`parity_dnf_lower_bound`, `parity_cnf_lower_bound`).
- [[dag-resolution-bsw-width-size]] — General (DAG-like) Resolution (`DagDer`, `dagRes_sound`, `treeRes_to_dagRes`) and Ben-Sasson–Wigderson (2001) Size–Width Trade-off Theorems (`bsw_dag_size_width`, `bsw_dag_exp_lower_bound`, `bsw_tree_size_lower_bound`).
- [[dag-resolution-tseitin-lower-bound]] — Tseitin formulas on expanding graphs (`FinGraph`, `tseitinCNF_unsat`, `satSubset_of_proper`), BSW width lower bound (`tseitin_dag_width_lower_bound`), and zero-hypothesis unconditional exponential General DAG Resolution lower bound on `K_n` (`completeGraph_tseitin_dag_exp_lower_bound`: `2^((n/3)^2 / 52)`).
- [[deterministic-time-hierarchy]] — Exponential time (`ExpBound`, `InEXP`, `p_subset_exp`, `symDTM_inEXP`), complement closure (`flipDTM`, `inP_compl`, `inEXP_compl`), effective `DTM` coding (`decodeDTM_encodeDTM`), unconditional `diagLang_not_inP`, and modular `p_ssubset_exp_of_universal` / `hartmanis_stearns_abstract`.
- [[three-barriers]] — Relativization, Natural Proofs, and Algebrization barriers.
- [[active-research-directions]] — GCT, Williams's algorithmic method, meta-complexity, and proof complexity.

## Sources (`wiki/sources/`)
- [[cook-2000-clay]] — Compiled notes from `raw/cook-2000-clay-summary.md` mapped to our formalization.

## Obstructions (`wiki/obstructions/`)
- [[classic-barriers]] — Formalized and planned barrier proofs in `src/Obstructions/`.
- [[relativization-barrier]] — Oracle DTMs (`OracleDTM`, `InPOracle`, `InNPOracle`), `diagOracle`, `univOracle`/`padDecider`, and verified `baker_gill_solovay`.
- [[natural-proofs-barrier]] — Truth-table counting, `IsLarge`/`IsCircuitConstructive`/`IsUsefulAgainstPPoly`, `fixSeed`, `PolyPRF`, and verified `razborov_rudich_barrier`.
- [[algebrization-barrier]] — Canonical multilinear extension (`mleEval`, `mleOracle`), `prefixFalseDTM`, and verified `exists_alg_collapse`/`exists_alg_separation`/`algebrization_barrier`.

## Decisions (`wiki/decisions/`)
- [[model-of-computation]] — Rationale for zipper-tape `Core.Defs.DTM` and future Mathlib `TM2` bridge.
