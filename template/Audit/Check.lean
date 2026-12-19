import Main

/-!
# Audit — Axiom Footprint Check

Run via `lake env lean Audit/Check.lean` (or `./scripts/audit.sh`).
A clean, unconditional proof must depend ONLY on Lean's standard axioms:
- `propext`
- `Classical.choice`
- `Quot.sound`

Any occurrence of `sorryAx`, `Lean.ofReduceBool`, or a custom axiom indicates
an incomplete or unverified proof.
-/

#print axioms Main.main_theorem
