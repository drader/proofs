# Live State — P vs NP Problem

- **Problem:** P vs NP Problem (Clay Millennium Prize Problem)
- **Category:** `custom-spec` (zipper-tape `DTM` over `List Bool`)
- **Specification Status:** `[SPEC_DRAFT]` (concrete `DTM`, `InP`, `InNP`, `PEqualsNP`, `PNeqNP` implemented; pending Mathlib `TM2` equivalence check)
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[millennium-overview]]`)

## Proved Ground Results (Pending First Local Audit)
- `Theory.Ground.Basic.polyBound_const`, `polyBound_id`, `polyBound_add`
- `Theory.Ground.Basic.univLang_inP`, `emptyLang_inP`, `univLang_inNP`
- `Obstructions.Sharpness.zero_step_ignores_input`

## Active Roadmap (Next Milestones)
1. **Verify baseline build:** Run `lake exe cache get && ./scripts/audit.sh` inside `problems/custom-spec/pnp/`.
2. **Prove `P ⊆ NP`:** Formalize `InP L → InNP L` in `src/Theory/Ground/PSubsetNP.lean` (requires a DTM wrapper that ignores the certificate and runs the decider on `x` after decoding `encodePair x w`).
3. **Formalize `3-SAT` and prove `3-SAT ∈ NP`:** Add `src/Theory/Ground/SAT.lean`.
4. **Formalize polynomial-time reductions (`≤_p`):** Prove `L₁ ≤_p L₂ → InP L₂ → InP L₁`.

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.main_obligation` (`PNeqNP`)

## Next Concrete Step
1. Run `lake exe cache get && ./scripts/audit.sh` in `problems/custom-spec/pnp/` to confirm the upgraded `DTM` formalization passes all checks.
