# Live State — Riemann Hypothesis

- **Problem:** Riemann Hypothesis (Clay Millennium Prize Problem)
- **Category:** `mathlib-spec` (uses Mathlib's canonical `RiemannHypothesis`)
- **Specification Status:** `[VERIFIED_IN_LEAN]` (Mathlib canonical statement)
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[l-functions]]`, `[[riemann-and-bsd]]`, `[[spectral-and-pde-methods]]`)

## Active Strategy
- Workspace initialized with Mathlib's `RiemannHypothesis` locked in `src/Statements.lean`.
- Ready for literature ingestion into `raw/` and decomposition of `Assumptions.Conjectures.OpenConjectures`.

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.rh_obligation`

## Current Blockers
- Run `lake exe cache get && ./scripts/audit.sh` before starting active development.

## Next Concrete Step
1. Fetch Mathlib cache (`lake exe cache get`) and run `./scripts/audit.sh`.
2. Add primary literature/notes to `raw/` and run `Ingest` to populate `wiki/concepts/` and `wiki/sources/`.
