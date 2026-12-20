# Audit & Milestone Snapshot — Milestones 1 to 4a

- **Date:** 2026-12-20
- **Repository:** `proofs/problems/custom-spec/pnp/`
- **Toolchain:** Lean `v4.36.0` / Mathlib `v4.36.0`
- **Axiom Audit Result:** `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Static Scan:** Zero escape hatches (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`) in `src/` excluding `src/Obstructions/`.

## Verified Commits
1. `0182282` — `Prepare P vs NP workspace with computable DTM core and research wiki`
   - `src/Core/Defs.lean`: `Bitstring`, `DecisionLanguage`, `TapeSymbol`, `Move`, `DTM`, `stepConfig`, `runDTM`, `acceptsIn`, `haltsIn`, `DecidesInTime`, `PolyBound`, `encodePair`, `InP`, `InNP`
   - `src/Statements.lean`: `PEqualsNP`, `PNeqNP`, `MainStatement`
   - `src/Theory/Ground/Basic.lean`: `polyBound_const`, `polyBound_id`, `polyBound_add`, `acceptAllDTM`, `rejectAllDTM`, `univLang_inP`, `emptyLang_inP`, `univLang_inNP`
   - `src/Obstructions/Sharpness.lean`: `zero_step_ignores_input`
2. `a3b5d53` — `Prove P ⊆ NP via in-place verifier DTM`
   - `src/Theory/Ground/PSubsetNP.lean`: `TapeEquiv`, `moveTape_equiv`, `runDTM_add`, `stepConfig_halted`, `runDTM_halted`, `verifierDTM` (23-state in-place decoder), `decoder_reaches_start` (`20 * (N^2 + 1)`), `p_subset_np`
3. `e364807` — `Prove PolyBound closure, Karp reductions, and NP-completeness theorem`
   - `src/Theory/Ground/Reductions.lean`: `polyBound_mono`, `polyBound_mul`, `polyBound_pow`, `polyBound_comp`, `computesInTime_output_length`, `composeDTM`, `PolyComputable`, `PolyReduces`, `polyReduces_refl`, `polyReduces_trans`, `polyReduces_closed_inP`, `NPComplete`, `npComplete_inP_implies_PEqualsNP`, `pNeqNP_implies_npComplete_not_inP`
4. `5ae8bce` — `Add CNF-SAT, 3-SAT, Tseitin clause splitting, and prefix-free encoding`
   - `src/Theory/Ground/SAT.lean`: `Literal`, `Clause`, `CNF`, `Is3CNF`, `evalLit`, `evalClause`, `evalCNF`, `Satisfiable`, `Satisfiable3CNF`, `satisfiable_iff_fin_assignment`, `splitClause`, `to3CNF`, `to3CNF_is3CNF`, `to3CNF_equisat`, `encodeCNF`, `decodeCNF`, `decodeCNF_encodeCNF`, `encodeCNF_injective`, `ThreeSATLang`, `sampleSat3CNF_in_ThreeSATLang`, `sampleUnsat3CNF_not_in_ThreeSATLang`
