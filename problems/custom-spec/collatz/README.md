# Collatz Conjecture (Lean 4 Workspace — `custom-spec`)

Lean 4 + Mathlib (`v4.36.0`) formalization workspace for the **Collatz (3n + 1) Conjecture**.

Because Mathlib `v4.36.0` does not ship a canonical `CollatzConjecture` definition, this workspace lives under `problems/custom-spec/collatz/` with an exact, self-contained formalization in `src/Core/Defs.lean` and `src/Statements.lean`.

## Quick Start

```bash
lake exe cache get
./scripts/audit.sh
```

Read `AGENTS.md` and `wiki/state.md` before beginning any work session.
