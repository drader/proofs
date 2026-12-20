---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Barriers.Circuits
tags:
  - circuits
  - p-poly
  - nonuniform-complexity
  - barriers
---

# Boolean Circuits & `P ⊆ P/poly`

Kernel-verified non-uniform circuit model and explicit polynomial-size Turing machine-to-circuit compiler establishing **`P ⊆ P/poly`** (`Theory.Barriers.Circuits`, commit `7b42d5e`).

## Straight-Line Circuit Model

- **`Gate`:** Five-constructor gate basis (`const b`, `wire w`, `not w`, `and w₁ w₂`, `or w₁ w₂`) evaluated sequentially by `evalGates` over an initial `n`-bit input wire environment.
- **`Circuit n`:** Pair `(gates : List Gate, output : Nat)` with size `circuitSize C := C.gates.length` and semantics `evalCircuit C x`.
- **`InPPoly L`:** Existence of a family `C : ∀ n, Circuit n` and a `PolyBound p` such that `circuitSize (C n) ≤ p n` and `L x ↔ evalCircuit (C x.length) x = true`.

## Monotonic Circuit Builder (`CBuilder`)

- `CBuilder` threads `(numInputs, gates)` with prefix extension `Extends b₁ b₂`, guaranteeing wire-evaluation stability (`extends_eval_eq`).
- Reusable combinators: `emit`, `emitAnd3` (2 gates), `emitOrFold`, `emitOrList`, `emitList`, and `emitOrAnd3` (disjunction of 3-way ANDs, `≤ 3 * triples.length + 1` gates), each proved with `_extends`, `_size_le`, `_wire_lt`, and `_eval` lemmas.

## DTM-to-Circuit Compiler (`dtmCircuit`)

Reusing the shifted tape-index semantics (`zipperCell`, `zipperCell_moveTape`, `runWithPos`, `runWithPos_bounds`) from [[cook-levin-tableau]]:

1. **Initial layer (`emitInitLayer`):** Encodes the initial tape `initTape x`, initial head column `S`, and start state `M.start` in `≤ 4 * tblWidth S + M.numStates` gates (`emitInitLayer_valid`, `emitInitLayer_matches`).
2. **Transition layer (`emitLayerStep`):** Maps time slice `t` to `t + 1` via frame + `cellWriteTriples`, `headMoveTriples`, and `stateNextTriples`, using at most `stepGateBudget M S` gates per step (`emitLayerStep_size_le`, `emitLayerStep_matches`).
3. **Full simulation (`dtmCircuit M S n`):** Iterates `S` layers and outputs wire `LF.state M.accept.val`, proving `dtmCircuit_size_le` (`O(S³)` gates) and `dtmCircuit_eval : evalCircuit (dtmCircuit M S x.length) x = acceptsIn M S x`.
4. **Main Theorem (`p_subset_ppoly`):** Combines `dtmCircuit_size_le`, `dtmCircuit_eval`, and `PolyBound` algebra from [[karp-reductions-and-np-completeness]] to prove **`InP L → InPPoly L`**.

## Connections
- Foundation for circuit lower-bound barriers in [[three-barriers]] and [[classic-barriers]] (specifically Razborov–Rudich Natural Proofs and future monotone / bounded-depth circuit lower bounds in Phase 3).
- Builds directly on [[dtm-and-complexity-classes]], [[karp-reductions-and-np-completeness]], and [[cook-levin-tableau]].
- Indexed in [[index]] and tracked in [[state]].
