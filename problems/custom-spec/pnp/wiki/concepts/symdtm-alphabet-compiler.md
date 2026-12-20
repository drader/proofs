---
type: concept
problem: pnp
status: verified
lean_modules:
  - Theory.Ground.SymDTM
tags:
  - turing-machine
  - compiler
  - alphabet-reduction
  - complexity-theory
---
# 8-Symbol `SymDTM` Compiler

`Theory.Ground.SymDTM` provides an 8-symbol Deterministic Turing Machine (`SymDTM`) over the tape alphabet `Sym = {blank, b0, b1, sep, m0, m1, c0, c1}` and a kernel-verified compiler `compileSymDTM : SymDTM → Core.Defs.DTM` targeting the 3-symbol zipper-tape model in [[dtm-and-complexity-classes]].

## Architecture

1. **3-Bit Cell Encoding (`symCode` / `decodeSym`):**
   - `Sym.blank` encodes to `(blank, blank, blank)`.
   - The 7 non-blank symbols (`b0`, `b1`, `sep`, `m0`, `m1`, `c0`, `c1`) encode to the 7 non-zero triples over `{bit false, bit true}` (`001` through `111`), verified by `decodeSym_symCode`.
2. **13-State Quadratic Preamble (`preambleTrans`):**
   - Expands a raw binary input string `x : Bitstring` on `initTape x` into 3-bit `Sym.b0`/`Sym.b1` cells on the right while preserving observational equivalence (`TapeEquiv` from [[p-subset-np]]).
   - Verified in `preamble_reaches_start` to reach `sState M M.start 0` within `16 * (x.length ^ 2 + 1)` steps.
3. **46-Micro-State Step Simulator (`simTrans`):**
   - Each `SymDTM` state `q` compiles to a 46-state block (`blockSize = 46`): read 3 bits, dispatch `M.transition`, write 3 bits back, and shift 0 or 3 cells (`stay` / `left` / `right`).
   - Verified in `simulate_one_step` (`≤ 7` binary steps per `SymDTM` step) and `simulate_steps` (`≤ 7 * t` binary steps for `t` macro-steps).

## Polynomial-Time Transfer Theorems

Combining the quadratic preamble and linear-factor step simulation gives a total time bound `T'(n) = 16 * (n^2 + 1) + 7 * T(n)`, which preserves `PolyBound` via [[karp-reductions-and-np-completeness]]:

- `symDTM_inP`: Any language decided by a polynomial-time `SymDTM` is in `InP`.
- `symDTM_inNP`: Any language verified by a polynomial-time `SymDTM` with polynomial witness length is in `InNP`.

## Role in the Roadmap

`SymDTM` eliminates low-level binary bit-stuffing overhead when building structured machines for [[boolean-satisfiability-and-3sat]] (`SATVerifier.lean` for `InNP ThreeSATLang`) and later Cook–Levin reductions. See [[state]] and [[index]] for the active milestone sequence.
