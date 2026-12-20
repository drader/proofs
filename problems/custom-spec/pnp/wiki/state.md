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
- `Obstructions.Sharpness`: `zero_step_ignores_input`

## Active Roadmap (Next Milestones)
1. ~~**Verify baseline build:**~~ Done (`./scripts/audit.sh` passed).
2. ~~**Prove `P ⊆ NP`:**~~ Done (`src/Theory/Ground/PSubsetNP.lean`).
3. ~~**Formalize `PolyBound` closure, Karp reductions (`≤_p`), and NP-completeness:**~~ Done (`src/Theory/Ground/Reductions.lean`).
4. **Formalize `3-SAT` and prove `3-SAT ∈ NP`:**
   - ~~**4a. CNF / 3-SAT syntax, Tseitin splitting, and prefix-free encoding:**~~ Done (`src/Theory/Ground/SAT.lean`).
   - **4b. Prove `ThreeSATLang ∈ NP`:** Build and verify the polynomial-time verifier DTM (or a reusable DTM programming / macro combinator layer) accepting `encodePair (encodeCNF φ) w`.
5. **Explore Cook–Levin or chosen separation direction:** Either build toward Cook–Levin (`3-SAT` NP-completeness) or formalize concrete barrier/circuit-lower-bound machinery (`Obstructions/` + `Theory/`).

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.main_obligation` (`PNeqNP`)

## Next Concrete Step
1. Begin Milestone 4b: build a clean reusable DTM combinator layer (or direct verifier DTM) to prove `InNP ThreeSATLang`.
