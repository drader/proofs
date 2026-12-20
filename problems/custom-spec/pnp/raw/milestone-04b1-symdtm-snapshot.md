# Milestone 4b-1 Audit Snapshot — 8-Symbol `SymDTM` Compiler

- **Date:** 2026-12-20
- **Commit:** `f09d743` (`Add 8-symbol SymDTM compiler to 3-symbol DTM with poly-time transfer`)
- **Lean / Mathlib:** `v4.36.0`
- **Audit Script:** `problems/custom-spec/pnp/scripts/audit.sh`
- **Result:** `[PASS]` static escape-hatch scan, 0 errors, 0 warnings across all targets (`Statements`, `Main`, `Tests`, `Obstructions`, `Audit`).
- **Axioms:** `'Main.main_theorem_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Verified Artifacts

### `src/Theory/Ground/SymDTM.lean`
- **8-symbol alphabet:** `Sym` (`blank`, `b0`, `b1`, `sep`, `m0`, `m1`, `c0`, `c1`) with 3-bit encoding `symCode` / `decodeSym` (`decodeSym_symCode`).
- **Machine model:** `SymTape`, `SymDTM`, `SymConfig`, `symMoveTape`, `symStep`, `runSymDTM`, `symInitTape`, `symAcceptsIn`, `symHaltsIn`, `SymDecidesInTime`.
- **Compiler (`compileSymDTM`):**
  - 13-state quadratic-time preamble (`preambleTrans`, `preamble_reaches_start`, `≤ 16 * (n^2 + 1)` steps) expanding binary input `x` into 3-bit `Sym` cells up to `TapeEquiv`.
  - 46-micro-state per-state step simulator (`simTrans`, `simulate_one_step`, `simulate_steps`, `≤ 7` binary steps per `SymDTM` step).
- **Transfer theorems:**
  - `compileSymDTM_halted_equiv`
  - `symDTM_inP` (`PolyBound T → SymDecidesInTime M T L → InP L`)
  - `symDTM_inNP` (polynomial-time `SymDTM` verifier with polynomial witness bound implies `InNP L`)

### `Tests/FiniteCases.lean`
- Added 2 `#guard` executable sanity checks on `compileSymDTM symAcceptFirstTrue` (`acceptsIn ... [true, false] = true` and `acceptsIn ... [false, true] = false`).
