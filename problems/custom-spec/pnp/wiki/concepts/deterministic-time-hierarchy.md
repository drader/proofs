---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Frontier.TimeHierarchy
tags:
  - complexity-theory
  - time-hierarchy
  - diagonalization
  - exp
---

# Deterministic Time Hierarchy (`P ⊆ EXP` & Unconditional Diagonalization)

Formalizes deterministic exponential time (`InEXP`), `P ⊆ EXP`, closure of **P** and **EXP** under complement, effective `DTM` encoding/decoding, unconditional diagonalization against **P** (`diagLang ∉ P`), and the modular Hartmanis–Stearns separation theorem on the exact single-tape `Core.Defs.DTM` model.

## Key Definitions & Verified Theorems

1. **Exponential Time (`InEXP`) & `P ⊆ EXP`:**
   - `ExpBound T := ∃ c d : Nat, ∀ n : Nat, T n ≤ 2 ^ (c * (n ^ d + 1))` and `InEXP L := ∃ M T, ExpBound T ∧ DecidesInTime M T L`.
   - `expBound_const`, `expBound_of_polyBound`, `expBound_add`, `expBound_mul`, and **`p_subset_exp : InP L → InEXP L`**.
   - **`symDTM_inEXP`**: transfers any 8-symbol `SymDTM` exponential-time decider to `InEXP` via `compileSymDTM` from [[symdtm-alphabet-compiler]].
2. **Closure Under Complement (`flipDTM`):**
   - `flipDTM M` swaps `M.accept` and `M.reject`, preserving halting time (`haltsIn_flipDTM`) and inverting acceptance on halting runs (`acceptsIn_flipDTM_iff`).
   - **`inP_compl`** and **`inEXP_compl`** establish closure of both **P** and **EXP** under complement; **`haltsIn_mono`** records step-count monotonicity.
3. **Effective `DTM` Enumeration & Prefix-Free Encoding:**
   - `encodeDTM` / `decodeDTM` with exact round-trip **`decodeDTM_encodeDTM`** and surjective triple enumeration **`enumDTMTriple_surj`** (reusing 2-adic pairing from [[relativization-barrier]]).
   - `encPrefixedDTM` / `decPrefixedDTM` with **`decPrefixedDTM_encPrefixedDTM`** wraps `encodeDTM M` and arbitrary padding via `encodePair` and `encUnary`.
4. **Unconditional Diagonalization Against P:**
   - `diagLang` accepts `x = encPrefixedDTM M pad` iff `M` does not accept `x` within `2 ^ |x|` steps.
   - **`diagLang_not_inP : ¬ InP diagLang`** is proved unconditionally by choosing `n = freshLen |(encPrefixedDTM M [])| c d` so `c * (n^d + 1) < 2 ^ n` and deriving a contradiction via `haltsIn_mono`.
5. **Modular Separation Interface (`P ⊊ EXP`):**
   - `UniversalDTMSimulator` packages an `ExpBound`-time single-tape `DTM` deciding `diagLang`, yielding **`diagLang_inEXP_of_universal`**, **`p_ssubset_exp_of_universal`**, and the general **`hartmanis_stearns_abstract`** separation theorem.

## Verification Boundary

- **Kernel-Verified (Unconditional):** `p_subset_exp`, `symDTM_inEXP`, `inP_compl`, `inEXP_compl`, `decodeDTM_encodeDTM`, `enumDTMTriple_surj`, `decPrefixedDTM_encPrefixedDTM`, `diagLang_not_inP`, and `hartmanis_stearns_abstract` (commit `c79d2a0`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Modular / Open Construction:** Instantiating `UniversalDTMSimulator` with an explicit single-tape universal `DTM` (analogous to Milestone 5b's syntactic `PolyComputable` DTM emitter for [[cook-levin-tableau]]).

## Connections
- [[state]] — Live roadmap and proved theorem registry.
- [[index]] — Full P vs NP wiki catalog.
- [[dtm-and-complexity-classes]] — Base `Core.Defs.DTM`, `PolyBound`, and `InP` definitions.
- [[symdtm-alphabet-compiler]] — 8-symbol compiler used in `symDTM_inEXP`.
- [[relativization-barrier]] — Shared pairing, prefix-free encoding, and `freshLen_spec` diagonalization primitives.
