# Live State — P vs NP Problem

- **Problem:** P vs NP Problem (Clay Millennium Prize Problem)
- **Category:** `custom-spec` (zipper-tape `DTM` over `List Bool`)
- **Specification Status:** `[SPEC_DRAFT]` (concrete `DTM`, `InP`, `InNP`, `PEqualsNP`, `PNeqNP` implemented and audited; pending Mathlib `TM2` equivalence check)
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[millennium-overview]]`)

## Proved Ground Results (Kernel-Verified, Zero Warnings)
- `Theory.Ground.Basic.polyBound_const`, `polyBound_id`, `polyBound_add`
- `Theory.Ground.Basic.univLang_inP`, `emptyLang_inP`, `univLang_inNP`
- `Theory.Ground.PSubsetNP.TapeEquiv`, `moveTape_equiv`, `verifierDTM`, `decoder_reaches_start`, **`p_subset_np` (`InP L → InNP L`)**
- `Obstructions.Sharpness.zero_step_ignores_input`

## Active Roadmap (Next Milestones)
1. ~~**Verify baseline build:**~~ Done (`./scripts/audit.sh` passed, axioms `[propext, Classical.choice, Quot.sound]`).
2. ~~**Prove `P ⊆ NP`:**~~ Done (`src/Theory/Ground/PSubsetNP.lean` + 4 `#guard` tests in `Tests/FiniteCases.lean`, zero warnings).
3. **Formalize `3-SAT` and prove `3-SAT ∈ NP`:** Add `src/Theory/Ground/SAT.lean` (CNF formula representation, binary encoding, polynomial-time verifier DTM).
4. **Formalize polynomial-time reductions (`≤_p`) and `PolyBound` closure:** Prove `PolyBound` closure under multiplication and composition, and `L₁ ≤_p L₂ → InP L₂ → InP L₁`.

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.main_obligation` (`PNeqNP`)

## Next Concrete Step
1. Begin Milestone 3 (`3-SAT ∈ NP` in `src/Theory/Ground/SAT.lean`) or Milestone 4 (`PolyBound` closure + polynomial-time reductions `≤_p`).
