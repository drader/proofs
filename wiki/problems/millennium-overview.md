# Millennium Prize Problems Overview

All seven Clay Millennium Prize Problems are organized under `problems/` according to whether their canonical Lean 4 statement already exists in Mathlib.

## Mathlib-Backed Specifications (`problems/mathlib-spec/`)
- **[[riemann]]** (`problems/mathlib-spec/riemann/`) — Riemann Hypothesis. Uses Mathlib's `RiemannHypothesis` directly in `src/Statements.lean`.

## Custom In-Repo Specifications (`problems/custom-spec/`)
Each workspace below starts with `[SPEC_DRAFT]` in `wiki/state.md` and requires `Tests/NonVacuity.lean` and `Obstructions/Sharpness.lean` before locking `src/Statements.lean`:
- **[[pnp]]** (`problems/custom-spec/pnp/`) — P vs NP Problem.
- **[[navier-stokes]]** (`problems/custom-spec/navier-stokes/`) — Navier–Stokes Existence and Smoothness.
- **[[yang-mills]]** (`problems/custom-spec/yang-mills/`) — Yang–Mills Existence and Mass Gap.
- **[[hodge]]** (`problems/custom-spec/hodge/`) — Hodge Conjecture.
- **[[bsd]]** (`problems/custom-spec/bsd/`) — Birch and Swinnerton-Dyer Conjecture.
- **[[poincare]]** (`problems/custom-spec/poincare/`) — Poincaré Conjecture *(proved by Perelman in 2003; included here as a complete Lean formalization workspace)*.
