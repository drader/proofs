---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Ground.PSubsetNP
tags:
  - complexity
  - p-vs-np
  - verified-theorem
  - turing-machine
---

# `P ⊆ NP` via In-Place Verifier DTM

This page summarizes the kernel-verified proof of `Theory.Ground.PSubsetNP.p_subset_np : InP L → InNP L`.

## Core Idea
Given any decider `M` witnessing `InP L`, we construct a verifier `verifierDTM M` that accepts `encodePair x w` iff `M` accepts `x`. Rather than requiring a multi-tape machine, `verifierDTM` decodes `encodePair x w` **in place** on the single zipper tape, erases the separator `[false, true]` and witness `w`, restores the tape head to the first symbol of `x`, and hands control to `M`.

## Key Components
- **Observational Tape Equivalence (`TapeEquiv`):** Two tapes are equivalent if they agree up to trailing blanks on both sides (`moveTape_equiv` preserves `TapeEquiv`). This cleanly hides leftover blanks from the erased witness `w`.
- **Execution Lemmas:** `runDTM_add`, `stepConfig_halted`, and `runDTM_halted` allow modular phase-by-phase composition of DTM runs.
- **23-State In-Place Decoder (`verifierDTM`):**
  - Unpacks doubled bits of `x` back into `x` on the left side of the tape.
  - Detects the `[false, true]` delimiter, sweeps right to erase `w`, and rewinds to the start of `x`.
  - Proved in `decoder_reaches_start` to finish in at most `20 * (N^2 + 1)` steps where `N = (encodePair x w).length`.
- **Main Theorem (`p_subset_np`):** Combines the quadratic decoding phase with `M`'s polynomial runtime using `PolyBound` closure.

## Verification
- Audited with zero warnings and standard axioms `[propext, Classical.choice, Quot.sound]`.
- Sanity-checked by 4 concrete `#guard` evaluations in `Tests/FiniteCases.lean`.

## Connections
- Built on [[dtm-and-complexity-classes]].
- Used alongside [[karp-reductions-and-np-completeness]] and tracked in [[state]].
