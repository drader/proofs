# Proofs — Lean 4 Research Workspaces & Cross-Problem LLM Wiki

A structured, model-agnostic Lean 4 + Mathlib (`v4.36.0`) monorepo for formalizing open mathematical problems, combining strict kernel-verification hygiene with a two-level Karpathy LLM Wiki knowledge base.

## Repository Structure

- **`template/`** — Reusable Lean 4 + Mathlib (`v4.36.0`) proof template featuring locked `Statements.lean`, `Assumptions/` (`Prop`-based conjectures, zero global `axiom`), `Obstructions/` (sharpness & dead ends), `Tests/` (`NonVacuity` & finite checks), `Audit/` (`#print axioms` & interface check), `scripts/audit.sh`, and local `AGENTS.md` + `raw/` + `wiki/`.
- **`problems/mathlib-spec/`** — Problems whose canonical statement already exists in Mathlib:
  - `riemann/` — Riemann Hypothesis (binds directly to Mathlib's `RiemannHypothesis`).
- **`problems/custom-spec/`** — Problems whose formal statement is defined and audited in-repo:
  - `collatz/` — Collatz Conjecture (exact standalone Lean 4 statement).
  - `pnp/` — P vs NP Problem (`[SPEC_DRAFT]`).
  - `navier-stokes/` — Navier–Stokes Existence and Smoothness (`[SPEC_DRAFT]`).
  - `yang-mills/` — Yang–Mills Existence and Mass Gap (`[SPEC_DRAFT]`).
  - `hodge/` — Hodge Conjecture (`[SPEC_DRAFT]`).
  - `bsd/` — Birch and Swinnerton-Dyer Conjecture (`[SPEC_DRAFT]`).
  - `poincare/` — Poincaré Conjecture (`[SPEC_DRAFT]`).
- **`raw/` & `wiki/`** — Cross-problem Karpathy LLM Wiki (`wiki/index.md`, `wiki/concepts/`, `wiki/bridges/`, `wiki/problems/`, `wiki/log.md`) connecting shared mathematical structures across all workspaces.
- **`AGENTS.md` & `CLAUDE.md`** — Model-agnostic operating contract for any AI agent or human collaborator.

## Quick Start (Any Problem Workspace)

```bash
cd problems/custom-spec/collatz   # or any other problem directory
lake exe cache get
./scripts/audit.sh
```

## Working with Any AI Model

Point any AI coding assistant (Claude, Gemini, Codex, Cursor, local models) to a problem folder and instruct it:

> Read `AGENTS.md` and `wiki/state.md` before making changes, and run `./scripts/audit.sh` before handoff.
