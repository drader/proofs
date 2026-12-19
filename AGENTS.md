# Root Agent & Cross-Problem LLM Wiki Schema (`proofs/`)

This file defines workspace-wide rules for all AI models and human collaborators working across the `proofs/` repository.

## 1. Repository Layout

- `template/` — Reusable Lean 4 + Mathlib (`v4.36.0`) proof template with `AGENTS.md`, `raw/`, `wiki/`, `src/`, `Tests/`, `Audit/`, and `scripts/audit.sh`.
- `problems/mathlib-spec/` — Problems whose canonical statement already exists in Mathlib (e.g., `riemann/`). `src/Statements.lean` imports only `Mathlib`.
- `problems/custom-spec/` — Problems whose formal statement is defined and audited in-repo (`pnp/`, `navier-stokes/`, `yang-mills/`, `hodge/`, `bsd/`, `poincare/`). Starts as `[SPEC_DRAFT]` and requires `Tests/NonVacuity.lean` and `Obstructions/Sharpness.lean`.
- `raw/` — Immutable cross-problem literature and general mathematical sources. Never edit files in `raw/`.
- `wiki/` — Cross-problem LLM Wiki connecting shared concepts, techniques, analogies, and bridges across all problems.

## 2. Two-Level Karpathy LLM Wiki Workflow

Every problem maintains its own self-contained `raw/` and `wiki/`, while the root `proofs/wiki/` maintains the cross-problem knowledge graph:

1. **Ingest**:
   - When adding a problem-specific source to `problems/<cat>/<prob>/raw/`, update that problem's `wiki/` first.
   - If a source, lemma, or obstruction touches a concept shared by 2+ problems (e.g., `[[l-functions]]`, `[[cohomology]]`, `[[spectral-and-pde-methods]]`), also update `proofs/wiki/concepts/` and `proofs/wiki/bridges/`, then update `proofs/wiki/index.md` and append to `proofs/wiki/log.md`.
2. **Query**:
   - Start from `proofs/wiki/index.md` for cross-problem questions, or `problems/<cat>/<prob>/wiki/index.md` for single-problem questions.
   - File valuable cross-problem discoveries back into `proofs/wiki/bridges/<a-and-b>.md` so insights compound rather than disappearing into chat logs.
3. **Lint**:
   - Periodically audit both root `proofs/wiki/` and problem-level `wiki/` for contradictions, orphan pages, broken `[[wikilinks]]`, and stale verification tags.

## 3. Mandatory Verification Tags

Every mathematical claim in any `wiki/` file must carry one of:
- `[VERIFIED_IN_LEAN]` — Backed by a Lean theorem passing `./scripts/audit.sh` with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `[CONJECTURE]` — Open mathematical claim or staged `Assumptions` field.
- `[REFUTED_IN_OBSTRUCTIONS]` — Disproved claim backed by a counterexample in `src/Obstructions/`.
- `[FROM_RAW_SOURCE]` — Extracted from an immutable source in `raw/` (cite filename).
- `[SPEC_DRAFT]` — Unfinalized problem formalization.
