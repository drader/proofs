# Milestone 7b Audit Snapshot — Unconditional Circuit Lower Bounds (Shannon & `PARITY_n`)

- **Date:** 2026-12-21
- **Commit:** `36b75cc` (`Prove Shannon counting lower bound and PARITY_n depth-2 DNF/CNF lower bounds`)
- **Lean / Mathlib Version:** `v4.36.0` (pure core Lean 4 in `CircuitLowerBounds.lean`, no Mathlib imports)
- **Audit Command:** `cd /Users/drader/repos/projects/proofs/problems/custom-spec/pnp && ./scripts/audit.sh`
- **Audit Result:** `[OK] All static, build, and axiom checks passed.` (zero errors, zero warnings in `Theory.Frontier.CircuitLowerBounds` and `Tests.FiniteCases`)
- **Axiom Audit:** `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Modules Added / Updated
- `src/Theory/Frontier/CircuitLowerBounds.lean` (new, 840 lines; covered by static escape-hatch scan)
- `src/Theory.lean` (added `import Theory.Frontier.CircuitLowerBounds`)
- `Tests/FiniteCases.lean` (added 4 `#guard` tests: `(allNormGates 2).length == 26`, `(allNormCircuits 1 1).length == 78`, `parityBits [true, false, true, true] == true`, `parityBits (flipBit [true, false, true, true] 2) == false`)

## Kernel-Verified Definitions & Theorems (`Theory.Frontier.CircuitLowerBounds`)
- **Section 1 (Finite Bitstrings, Truth Tables & List Pigeonhole):** `allBoolLists`, `allBoolLists_length`, `mem_allBoolLists`, `allBoolLists_nodup`, `bitstringIdx`, `bitstringIdx_lt`, `allBoolLists_getD_length`, `bitstringIdx_allBoolLists_getD`, `exists_mem_not_mem_of_nodup_lt`
- **Section 2 (Circuit Normalization & Shannon's Counting Lower Bound):** `allNormGates` (`allNormGates_length`), `allListsOfLen` (`allListsOfLen_length`, `mem_allListsOfLen`), `allNormCircuits` (`allNormCircuits_length`), `clampWire`, `normGate`, `normGates`, `normCircuit` (`normCircuit_mem`, `evalCircuit_normCircuit`), `circuitTT`, `fnOfTT`, **`shannon_counting`**, **`shannon_exponential_lower_bound`** (`∀ n ≥ 5, ∃ f : Bitstring → Bool, ∀ C : Circuit n, (∀ x, x.length = n → evalCircuit C x = f x) → 2 ^ n / (4 * n) < circuitSize C`)
- **Section 3 (Explicit Exponential Depth-2 DNF & CNF Lower Bounds for `PARITY_n`):** `parityBits`, `flipBit` (`flipBit_length`, `flipBit_getD_eq`, `flipBit_getD_ne`, `parityBits_flipBit`), `parityBits_filter_length`, `Term`, `DNF`, `evalTerm`, `evalDNF`, `bitsAssign`, `parity_dnf_lower_bound_target`, **`parity_dnf_lower_bound`** (`1 ≤ n → 2 ^ (n - 1) ≤ d.length`), `dualDNF`, `evalDNF_dualDNF`, **`parity_cnf_lower_bound`** (`1 ≤ n → 2 ^ (n - 1) ≤ φ.length`)
