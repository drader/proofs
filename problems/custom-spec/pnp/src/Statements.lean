import Core.Defs

/-!
# Target Statements — P vs NP

Defines both `PEqualsNP` (`NP ⊆ P`, since `P ⊆ NP` holds unconditionally)
and `PNeqNP` (`¬ PEqualsNP`).

STATUS: `[SPEC_DRAFT]` — Review the `DTM` model in `src/Core/Defs.lean` and
confirm equivalence with standard multi-tape / Mathlib `TM2` definitions before
permanently locking this file.
-/

namespace Statements

/-- Every language in NP is also in P (`P = NP`). -/
def PEqualsNP : Prop :=
  ∀ L : Core.Defs.DecisionLanguage, Core.Defs.InNP L → Core.Defs.InP L

/-- There exists a language in NP that is not in P (`P ≠ NP`). -/
def PNeqNP : Prop :=
  ¬ PEqualsNP

/-- Primary target statement (`P ≠ NP`). -/
abbrev MainStatement : Prop := PNeqNP

end Statements
