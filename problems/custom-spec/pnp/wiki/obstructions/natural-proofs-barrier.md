---
type: obstruction
problem: pnp
status: verified
lean_modules:
  - Obstructions.NaturalProofs
  - Obstructions.DeadEnds
tags:
  - barrier
  - natural-proofs
  - razborov-rudich
  - boolean-circuits
  - prf
---

# Natural Proofs Barrier (Razborov–Rudich)

Kernel-verified formalization of the Razborov–Rudich (1997) **Natural Proofs** barrier in `src/Obstructions/NaturalProofs.lean` (`2689d93`, zero warnings), built directly over the straight-line Boolean circuit model from [[boolean-circuits-and-ppoly]].

## Exact Finite Counting & Naturality

- `allInputs n` and `allTruthTables n` enumerate all `2^n` inputs and `2^(2^n)` truth tables of `n`-variable Boolean functions, with exact integer counting (`countTrue`, `countProp`, `distNat`) avoiding rational/real-number rounding.
- A combinatorial property `C : TruthTableProp` satisfies:
  - **Largeness (`IsLarge C`)**: `∃ k n₀, ∀ n ≥ n₀, 2^(2^n) ≤ 2^(k * n) * countProp n C`.
  - **Constructivity**: `IsPConstructive C` (`InP (propLang C)`) and `IsCircuitConstructive C` (`P/poly(2^n)` circuits on truth tables), linked by **`isPConstructive_implies_circuitConstructive`** via `Theory.Barriers.Circuits.p_subset_ppoly`.
  - **Usefulness (`IsUsefulAgainstPPoly C`)**: for every polynomial size bound `s`, eventually every `n`-input circuit of size `≤ s n` has `C n (truthTable n (evalCircuit M)) = false`.
- `IsNaturalProof C` combines largeness, `P/poly`-constructivity, and usefulness against `P/poly`; `IsPNaturalProof C` requires `InP`-constructivity.

## Circuit Seed Specialization & `PolyPRF`

- `fixSeed (C : Circuit (m + n)) (seed : Bitstring) : Circuit n` remaps wire indices (`remapWire`, `remapGate`) and prepends `m` constant gates (`seedConstGates`), preserving polynomial size (`fixSeed_size : circuitSize (fixSeed C seed) = m + circuitSize C`) and exact semantics (`fixSeed_eval : evalCircuit (fixSeed C seed) x = evalCircuit C (seed ++ x)`).
- `PolyPRF` models a `P/poly`-computable pseudorandom function family whose outputs are indistinguishable from uniformly random `n`-variable Boolean functions by any `P/poly(2^n)` truth-table distinguisher up to advantage `< 2^{-k n}`.

## Verified Barrier & Tightness

- **`razborov_rudich_barrier : ExistsPolyPRF → ¬ ∃ C, IsNaturalProof C`**: any `P/poly`-natural proof yields a `P/poly(2^n)` distinguisher that rejects every `fixSeed (F.circuit n) seed` (by usefulness) while accepting at least a `2^{-k n}` fraction of random truth tables (by largeness), contradicting PRF security.
- **`razborov_rudich_p_constructive : ExistsPolyPRF → ¬ ∃ C, IsPNaturalProof C`**: immediate corollary for `InP`-constructive natural proofs.
- **Tightness (`constTrueProp_large_and_constructive`)**: dropping usefulness admits a property that is both `IsLarge` and `IsCircuitConstructive`.

## Related Pages

- [[classic-barriers]] — Index of verified and planned barrier formalizations in `src/Obstructions/`.
- [[three-barriers]] — Overview of Relativization, Natural Proofs, and Algebrization.
- [[relativization-barrier]] — Baker–Gill–Solovay relativization barrier (`Obstructions.Relativization`).
- [[boolean-circuits-and-ppoly]] — Underlying `Circuit`, `InPPoly`, and `p_subset_ppoly` formalization.
- [[state]] — Live project roadmap and next active milestone (Algebrization).
- [[index]] — Full P vs NP wiki catalog.
