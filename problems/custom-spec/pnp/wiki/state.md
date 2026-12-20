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
- `Obstructions.Sharpness`: `zero_step_ignores_input`

## Active Roadmap (Next Milestones)
1. ~~**Verify baseline build:**~~ Done (`./scripts/audit.sh` passed).
2. ~~**Prove `P ⊆ NP`:**~~ Done (`src/Theory/Ground/PSubsetNP.lean`).
3. ~~**Formalize `PolyBound` closure, Karp reductions (`≤_p`), and NP-completeness:**~~ Done (`src/Theory/Ground/Reductions.lean`).
4. **Formalize `3-SAT` and prove `3-SAT ∈ NP`:** Add `src/Theory/Ground/SAT.lean` (CNF formula representation, binary encoding, polynomial-time verifier DTM).
5. **Explore Cook–Levin or chosen separation direction:** Either build toward Cook–Levin (`3-SAT` NP-completeness) or formalize concrete barrier/circuit-lower-bound machinery (`Obstructions/` + `Theory/`).

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.main_obligation` (`PNeqNP`)

## Next Concrete Step
1. Begin Milestone 4 (`3-SAT ∈ NP` in `src/Theory/Ground/SAT.lean`).
