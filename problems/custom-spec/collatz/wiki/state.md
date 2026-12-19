# Live State — Collatz Conjecture

- **Problem:** Collatz Conjecture (3n + 1 Problem)
- **Category:** `custom-spec` (not defined in Mathlib `v4.36.0`; exact standalone Lean 4 statement)
- **Specification Status:** `[VERIFIED_IN_LEAN]` (exact statement locked in `src/Statements.lean`)
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[other-open-problems]]`)

## Active Strategy
- Exact Collatz map (`collatzStep`, `collatzIter`) and `MainStatement` are formalized in `src/Core/` and `src/Statements.lean`.
- Boundary sharpness (`zero_never_reaches_one`) and finite trajectories (`n = 3` in 7 steps, `n = 27` in 111 steps) are included.

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.collatz_obligation`

## Current Blockers
- Run `lake exe cache get && ./scripts/audit.sh` before starting active development.

## Next Concrete Step
1. Run `lake exe cache get && ./scripts/audit.sh` to verify the baseline workspace.
2. Ingest literature (e.g., Terras stopping-time results, Tao's almost-all-orbits theorem, Syracuse reduction) into `raw/` and decompose `OpenConjectures`.
