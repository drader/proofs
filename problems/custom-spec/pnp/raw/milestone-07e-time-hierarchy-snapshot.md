# Audit Snapshot — Milestone 7e: Deterministic Time Hierarchy (`TimeHierarchy.lean`)

- **Date:** 2026-12-21
- **Commit:** `c79d2a0` (`Formalize Deterministic Time Hierarchy foundations (P ⊆ EXP, complement closure, unconditional diagLang ∉ P)`)
- **Lean Version:** `v4.36.0` (pure core Lean 4, zero Mathlib imports in `TimeHierarchy.lean`)
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (46 jobs library, 30 jobs tests, 20 jobs audit; zero warnings in `TimeHierarchy.lean`, `Theory.lean`, `Tests/FiniteCases.lean`)
- **Axioms (`Main.main_theorem_conditional`):** `[propext, Classical.choice, Quot.sound]`

## Files Added / Modified
- `src/Theory/Frontier/TimeHierarchy.lean` (new)
- `src/Theory.lean` (`import Theory.Frontier.TimeHierarchy`)
- `Tests/FiniteCases.lean` (4 `#guard` checks for `flipDTM`, `decodeDTM`, `decPrefixedDTM`)

## Kernel-Verified Definitions & Theorems (`Theory.Frontier.TimeHierarchy`)
- `ExpBound (T : Nat → Nat) : Prop` (`∃ c d, ∀ n, T n ≤ 2 ^ (c * (n ^ d + 1))`)
- `InEXP (L : DecisionLanguage) : Prop`
- `lt_two_pow`, `le_two_pow`, `expBound_const`, `expBound_of_polyBound`, `expBound_add`, `expBound_mul`
- `p_subset_exp : InP L → InEXP L`
- `symDTM_inEXP : ExpBound T → SymDecidesInTime M T L → InEXP L`
- `flipDTM : DTM → DTM`, `haltsIn_flipDTM`, `acceptsIn_flipDTM_iff`
- `inP_compl : InP L → InP (fun x => ¬ L x)`
- `inEXP_compl : InEXP L → InEXP (fun x => ¬ L x)`
- `haltsIn_mono`
- `encodeDTM : DTM → Nat`, `decodeDTM : Nat → DTM`, `decodeDTM_encodeDTM`
- `enumDTMTriple`, `enumDTMTriple_surj`
- `encPrefixedDTM`, `decPrefixedDTM`, `decPrefixedDTM_encPrefixedDTM`
- `diagLang : DecisionLanguage`
- `diagLang_not_inP : ¬ InP diagLang` (unconditional)
- `UniversalDTMSimulator` (modular interface for single-tape `ExpBound`-time universal simulator)
- `diagLang_inEXP_of_universal : UniversalDTMSimulator → InEXP diagLang`
- `p_ssubset_exp_of_universal : UniversalDTMSimulator → (∀ L, InP L → InEXP L) ∧ ∃ L, InEXP L ∧ ¬ InP L`
- `hartmanis_stearns_abstract`
