# Agent & LLM Wiki Schema (Problem Workspace)

This file is the single source of truth for any AI model or human collaborator working in this Lean 4 proof repository.

## 1. Session Startup Protocol (Mandatory)

Before editing any file or proposing a proof strategy, read in this order:
1. `wiki/state.md` — current active strategy, open conjectures, blockers, and next concrete step.
2. `wiki/index.md` — catalog of all compiled concepts, sources, obstructions, and decisions.
3. `src/Statements.lean` — locked target statement(s).

## 2. Hard Lean 4 Verification Rules

- **Never modify `src/Statements.lean`** without explicit human approval (unless the specification is still marked `[SPEC_DRAFT]` in `wiki/state.md` and the user explicitly asks to refine it).
- **Never introduce escape hatches** in production code (`src/` excluding `src/Obstructions/`): no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `opaque`, or `set_option maxHeartbeats 0`.
- **Stage unproven claims safely**: Put unproven intermediate conjectures in `src/Assumptions/Conjectures.lean` and external literature theorems in `src/Assumptions/Literature.lean` as `Prop` fields inside structures—never as global `axiom` declarations.
- **Record dead ends**: Whenever a proof idea fails or a constraint boundary proves sharp, formalize the counterexample in `src/Obstructions/` and document it in `wiki/obstructions/`.
- **Enforce 1-to-1 path-to-namespace mapping**: `src/Theory/A/B.lean` must use `namespace Theory.A.B`. Keep individual `.lean` files compact (~100–250 lines).
- **Audit before handoff**: Run `./scripts/audit.sh` before ending a session and record the exact result in `wiki/log.md`.

## 3. Karpathy LLM Wiki Layer (`raw/` and `wiki/`)

This workspace follows the three-layer LLM Wiki architecture:
- **`raw/` (Immutable ground truth)**: Papers, PDFs, notes, and excerpts. Agents read `raw/` and **never modify** files inside it.
- **`wiki/` (Agent-compiled knowledge base)**: Interlinked Markdown pages using `[[wikilinks]]`. Agents own and maintain this layer.
- **`AGENTS.md` (This schema)**: Governs structure, verification tags, and workflows.

### Mandatory Claim Verification Tags
Every mathematical claim written into `wiki/` MUST carry one of these tags to prevent hallucination propagation:
- `[VERIFIED_IN_LEAN]` — Allowed **only** if the named Lean declaration compiles and passes `./scripts/audit.sh` with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `[CONJECTURE]` — Open claim staged in `src/Assumptions/` or under investigation.
- `[REFUTED_IN_OBSTRUCTIONS]` — Disproved claim backed by a counterexample in `src/Obstructions/`.
- `[FROM_RAW_SOURCE]` — Claim extracted from a file in `raw/` (must cite the exact filename).
- `[SPEC_DRAFT]` — Preliminary formalization of a problem statement not yet locked.

### Three Core Operations
1. **Ingest**: When a new file is added to `raw/`:
   - Read it without modifying `raw/`.
   - Create a summary page in `wiki/sources/<slug>.md`.
   - Update affected pages in `wiki/concepts/`, `wiki/obstructions/`, or `wiki/decisions/` with `[[wikilinks]]`.
   - Update `wiki/index.md` and append an entry to `wiki/log.md`.
   - If the source reveals cross-problem connections, also update `../../../wiki/concepts/` or `../../../wiki/bridges/` at the root `proofs/` level.
2. **Query**: Answer questions by reading `wiki/index.md` first, then drilling into relevant pages. File valuable new syntheses or analyses back into `wiki/concepts/` or `wiki/decisions/` so insights compound across sessions.
3. **Lint**: Periodically scan `wiki/` for contradictions, stale claims, orphan pages, broken `[[wikilinks]]`, and any `[VERIFIED_IN_LEAN]` tag whose Lean declaration no longer compiles.

## 4. Session Handoff Protocol

Before finishing any work session:
1. Update `wiki/state.md` (keep under ~80 lines: active strategy, open obligations, next step).
2. Append a dated entry to `wiki/log.md` (`YYYY-MM-DD | Agent/Human | Action | Summary | Audit Status | Next Step`).
3. Update `wiki/index.md` if any wiki page was added or renamed.
