---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Frontier.CircuitLowerBounds
tags:
  - circuit-complexity
  - shannon-counting
  - parity
  - dnf-cnf
  - lower-bound
  - phase-3
---

# Unconditional Circuit Lower Bounds: Shannon's Counting Bound & `PARITY_n` Depth-2 Separations

**Milestone 7b** proves two foundational unconditional circuit lower bounds directly over our `Circuit` model from [[boolean-circuits-and-ppoly]] and `CNF` representation from [[boolean-satisfiability-and-3sat]]:

1. **Non-explicit exponential lower bound for general Boolean circuits (Shannon 1949):** Almost all $n$-bit Boolean functions require straight-line circuits of size $> 2^n / (4n)$.
2. **Explicit exponential lower bound for depth-2 circuits (`PARITY_n`):** Every DNF or CNF computing `PARITY_n` requires at least $2^{n-1}$ terms or clauses.

## Context: Why These Bounds Matter in the Barrier Landscape

By [[boolean-circuits-and-ppoly]] (`p_subset_ppoly`), proving a super-polynomial circuit lower bound for an explicit language in `NP` suffices to prove `P ≠ NP`. Shannon's counting argument shows that exponentially hard functions exist in abundance, yet constructing an *explicit* hard function for unrestricted circuits hits [[natural-proofs-barrier]] and [[three-barriers]]. Restricting circuit depth (starting with depth-2 DNF/CNF for `PARITY_n`, and extending in the literature to `AC⁰` via Håstad's switching lemma) is the canonical setting where explicit exponential lower bounds succeed without colliding with Razborov–Rudich (see [[active-research-directions]]).

## Formalization (`Theory.Frontier.CircuitLowerBounds`)

All definitions and theorems are formalized in pure core Lean 4 (no Mathlib imports) over `Core.Defs`, `Theory.Ground.SAT`, and `Theory.Barriers.Circuits`, verified under standard axioms `[propext, Classical.choice, Quot.sound]` in commit `36b75cc`:

1. **Finite Bitstrings, Truth Tables & List Pigeonhole:**
   - `allBoolLists n` enumerates all $2^n$ bitstrings of length $n$ with exact length (`allBoolLists_length`), completeness (`mem_allBoolLists`), and duplicate-freedom (`allBoolLists_nodup`).
   - `bitstringIdx` provides an explicit bijection into `Fin (2^n)` (`bitstringIdx_lt`, `bitstringIdx_allBoolLists_getD`), paired with a constructive list pigeonhole lemma (`exists_mem_not_mem_of_nodup_lt`).
2. **Circuit Normalization & Shannon's Counting Lower Bound (`shannon_counting`, `shannon_exponential_lower_bound`):**
   - `clampWire`, `normGate`, `normGates`, and `normCircuit` normalize any `Circuit n` of size $\le s$ so all gate wire indices lie in `0 ..< k` (with $k = n + s + 1$) while preserving exact evaluation on all length-$n$ inputs (`evalCircuit_normCircuit`).
   - `allNormGates k` and `allNormCircuits n s` constructively enumerate all normalized circuits of size $\le s$, with exact cardinality bounds (`allNormGates_length`, `allNormCircuits_length`).
   - Comparing the finite image of `circuitTT` against all $2^{2^n}$ truth tables yields **`shannon_counting`** and **`shannon_exponential_lower_bound`**: for all $n \ge 5$, there exists $f : \text{Bitstring} \to \text{Bool}$ such that every `C : Circuit n` computing $f$ on length-$n$ inputs satisfies:
     $$\frac{2^n}{4n} < \text{circuitSize}\ C.$$
3. **Explicit Exponential Depth-2 DNF & CNF Lower Bounds for `PARITY_n` (`parity_dnf_lower_bound`, `parity_cnf_lower_bound`):**
   - `parityBits` computes XOR over a bitstring; `flipBit x i` flips bit $i$ and flips parity (`parityBits_flipBit`), while `parityBits_filter_length` proves that exactly $2^{n-1}$ inputs of length $n \ge 1$ have each parity value.
   - `Term` and `DNF` model depth-2 OR-of-ANDs over `Literal` from `Theory.Ground.SAT` (`evalTerm`, `evalDNF`, `bitsAssign`). Any term satisfied by a `PARITY_n` input must mention every variable `0 ..< n` (otherwise flipping an omitted variable preserves satisfaction while flipping parity), so each term covers at most one accepting input (`parity_dnf_lower_bound_target`).
   - **`parity_dnf_lower_bound`:** For $n \ge 1$, every DNF computing `PARITY_n` has at least $2^{n-1}$ terms (`2 ^ (n - 1) ≤ d.length`).
   - Via De Morgan duality (`dualDNF`, `evalDNF_dualDNF`), **`parity_cnf_lower_bound`** proves the matching bound for every `CNF` computing `PARITY_n` (`2 ^ (n - 1) ≤ φ.length`).

## Cross-References
- [[state]] — Live milestone tracker (Milestone 7b verified).
- [[index]] — Problem wiki catalog.
- [[boolean-circuits-and-ppoly]] — Underlying `Gate`, `Circuit`, `evalCircuit`, `circuitSize`, and `p_subset_ppoly`.
- [[boolean-satisfiability-and-3sat]] — Underlying `Literal`, `Clause`, and `CNF` definitions.
- [[natural-proofs-barrier]] — Why general explicit circuit lower bounds face the Razborov–Rudich barrier.
- [[proof-complexity-resolution-php]] — Companion Phase 3 unconditional lower bound (`PHP_n` in tree-like Resolution).
- [[active-research-directions]] — Frontier circuit lower-bound programs (`AC⁰`, monotone circuits, Williams's method).
