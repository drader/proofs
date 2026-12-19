# Lean 4 Mathematical Proof Template

A structured Lean 4 + Mathlib template designed for active mathematical research that scales cleanly to large, machine-verified releases.

## Architecture

The repository enforces a strict one-way dependency hierarchy:

- `src/Core/` — Fundamental definitions (`Defs.lean`) and constraint bundles (`Constraints.lean`). Contains no proof tactics or conjectures.
- `src/Statements.lean` — Locked, minimal target statements (`def ... : Prop`). Keep this file tiny so `lake build Statements` compiles quickly and external reviewers (or `comparator`) can verify the claim at a glance. If your target statement already lives in Mathlib, import only `Mathlib` here.
- `src/Assumptions/` — Unproved intermediate conjectures (`Conjectures.lean`) and staged external literature results (`Literature.lean`), packaged as `Prop` fields inside structures (`OpenConjectures`, `OpenLiterature`) rather than global `axiom` declarations.
- `src/Theory/` — Proof development organized into small, single-purpose modules (~100–250 lines each) whose file paths match their namespaces 1-to-1:
  - `Ground/` — Foundational lemmas and discharging proofs.
  - `Formalism/` — Conditional reductions from `Assumptions` to `Statements`.
  - `Development/` — Constructions that discharge `OpenConjectures` and `OpenLiterature`.
- `src/Supplements/MainGlue.lean` — Thin glue layer connecting `Theory.Formalism` and `Theory.Development`.
- `src/Main.lean` — Minimal entry point importing only `Statements` and `Supplements.MainGlue`.
- `src/BuildAid/` — Reserved for non-mathematical build helpers (e.g., library-suggestion deny lists on large projects).
- `src/Obstructions/` — Boundary sharpness proofs (`Sharpness.lean`) and formalized dead ends / counterexamples (`DeadEnds.lean`). Excluded from `Main`'s import closure.
- `Tests/` — Constraint non-vacuity witnesses (`NonVacuity.lean`) and finite computational regression checks (`FiniteCases.lean`).
- `Audit/` — Statement interface verification (`StatementCheck.lean`) and `#print axioms` check (`Check.lean`).
- `scripts/audit.sh` — Automated static scan for escape hatches (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `opaque`), full build, and axiom audit.

## Quick Start

1. Copy this template directory into `problems/<your-problem-name>` and update `name` in `lakefile.toml`.
2. Fetch prebuilt Mathlib `.olean` caches:
   ```bash
   lake exe cache get
   ```
3. Verify the locked statement builds cleanly:
   ```bash
   lake build Statements
   ```
4. Run the full build and audit suite:
   ```bash
   ./scripts/audit.sh
   ```

## Research Workflow

1. **Lock the specification**: Define your objects in `src/Core/`, constraints in `src/Core/Constraints.lean`, and target proposition in `src/Statements.lean`.
2. **Prove non-vacuity immediately**: Construct at least one concrete witness in `Tests/NonVacuity.lean` to guarantee your constraints are not mutually contradictory.
3. **Stage conjectures safely**: Put unproven intermediate claims in `src/Assumptions/Conjectures.lean` as `Prop` fields and build the top-level reduction in `src/Theory/Formalism/Reduction.lean`.
4. **Record dead ends**: Whenever an approach fails or a constraint boundary proves sharp, formalize the counterexample under `src/Obstructions/` so it is never retried.
5. **Discharge and audit**: Replace each open field in `src/Theory/Development/MainStep.lean` with a proved term, then run `./scripts/audit.sh` (and optionally `lean4checker`) to confirm only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) remain.
