import Core.Constraints

/-!
# Tests — Non-Vacuity Witnesses

Every constraint structure in `Core.Constraints` MUST be inhabited here.
If this file fails to compile, the problem constraints may be mutually
contradictory (making the main theorem vacuously true).
-/

namespace Tests.NonVacuity

/-- Minimal concrete witness satisfying all constraints (`n = 4`). -/
def witness4 : Core.Constraints.AdmissibleConfig where
  n := 4
  lower_bound := by decide
  is_even := ⟨2, rfl⟩

/-- Second witness (`n = 6`) showing the admissible set is not a singleton. -/
def witness6 : Core.Constraints.AdmissibleConfig where
  n := 6
  lower_bound := by decide
  is_even := ⟨3, rfl⟩

/-- Formal proof that the constraint domain is non-empty. -/
theorem admissible_nonempty : Nonempty Core.Constraints.AdmissibleConfig :=
  ⟨witness4⟩

end Tests.NonVacuity
