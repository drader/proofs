---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Ground.Reductions
tags:
  - complexity
  - reductions
  - np-completeness
  - verified-theorem
---

# Karp Reductions & NP-Completeness

This page compiles the verified reduction and completeness machinery in `src/Theory/Ground/Reductions.lean`.

## Polynomial Bound Algebra
`PolyBound` is proved closed under:
- Monotonicity (`polyBound_mono`)
- Multiplication (`polyBound_mul`)
- Constant powers (`polyBound_pow`)
- Composition (`polyBound_comp`)

## Sequential DTM Composition & Output Bounds
- **`computesInTime_output_length`:** Any single-tape DTM running for `t` steps on input `x` produces an output of length at most `x.length + t + 1`.
- **`composeDTM`:** Chains a transducer DTM `M₁` directly into a second DTM `M₂` (resetting the head and forwarding the output tape). Verified with `#guard` tests in `Tests/FiniteCases.lean`.

## Karp Reductions (`≤_p`) & Main Theorems
- **`PolyComputable f`:** `f : Bitstring → Bitstring` is computable by a DTM within a `PolyBound`.
- **`PolyReduces L₁ L₂` (`L₁ ≤_p L₂`):** There exists `PolyComputable f` such that `∀ x, L₁ x ↔ L₂ (f x)`.
- **Preorder laws:** `polyReduces_refl` and `polyReduces_trans`.
- **Downward closure of `P` (`polyReduces_closed_inP`):** If `L₁ ≤_p L₂` and `InP L₂`, then `InP L₁`.
- **`NPComplete L`:** `InNP L ∧ ∀ L', InNP L' → PolyReduces L' L`.
- **Fundamental Theorem of NP-Completeness (`npComplete_inP_implies_PEqualsNP`):** If any `NPComplete` language is in `P`, then `PEqualsNP`.
- **Contrapositive (`pNeqNP_implies_npComplete_not_inP`):** If `PNeqNP`, no `NPComplete` language lies in `P`.

## Connections
- Extends [[dtm-and-complexity-classes]] and [[p-subset-np]].
- Target framework for [[boolean-satisfiability-and-3sat]] (Cook–Levin roadmap) and [[cook-2000-clay]].
- Tracked in [[state]] and linked from root [[computational-complexity]].
