# Live State — Birch and Swinnerton-Dyer Conjecture

- **Problem:** Birch and Swinnerton-Dyer Conjecture (Clay Millennium Prize Problem)
- **Category:** `custom-spec` (in-repo formal specification)
- **Specification Status:** `[SPEC_DRAFT]` — **must be refined and locked against the official Clay statement before major proof work**
- **Lean / Mathlib Version:** `v4.36.0`
- **Cross-Problem Wiki:** `../../../wiki/index.md` (`[[l-functions]]`, `[[cohomology]]`, `[[riemann-and-bsd]]`)

## Active Strategy
- Initialized compiling skeleton from `template/`.
- Requires formalizing the Mordell–Weil rank over Q, Hasse–Weil L-function analytic continuation at s = 1, and Tate–Shafarevich / regulator invariants.

## Open Conjectures & Literature Obligations
- `[SPEC_DRAFT]` Finalize `src/Core/Defs.lean`, `src/Core/Constraints.lean`, and `src/Statements.lean`.
- `[CONJECTURE]` `Assumptions.Conjectures.OpenConjectures.main_obligation`

## Current Blockers
- Specification is still `[SPEC_DRAFT]`.

## Next Concrete Step
1. Run `lake exe cache get && ./scripts/audit.sh` to verify the baseline workspace.
2. Ingest the official Clay problem description into `raw/` and refine `src/Core/` + `src/Statements.lean`.
