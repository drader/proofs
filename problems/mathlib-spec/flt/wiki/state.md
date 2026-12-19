# Live State — Fermat's Last Theorem

- **Problem:** Fermat's Last Theorem
- **Category:** `mathlib-spec` (uses Mathlib's canonical `FermatLastTheorem`)
- **Specification Status:** `[VERIFIED_IN_LEAN]` (Mathlib canonical statement)
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[other-open-problems]]`, `[[l-functions]]`)

## Active Strategy
- Bound directly to `Mathlib.NumberTheory.FLT.Basic.FermatLastTheorem`.
- Sharpness at `n = 2` (`3^2 + 4^2 = 5^2`) formalized in `src/Obstructions/Sharpness.lean`.

## Open Conjectures & Literature Obligations
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.flt_obligation`

## Next Concrete Step
1. Run `lake exe cache get && ./scripts/audit.sh`.
2. Decompose into classical small exponents (`n = 3`, `n = 4`) and modular-forms reductions.
