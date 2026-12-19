import Statements
import Assumptions.Conjectures
import Assumptions.Literature

/-!
# Formalism — Conditional Reduction

Express the high-level reduction from open conjectures and literature statements
to `Statements.MainStatement`. This allows the top-level proof skeleton to be
type-checked long before every supporting lemma is completed.
-/

namespace Theory.Formalism.Reduction

theorem main_of_assumptions
    (hC : Assumptions.Conjectures.OpenConjectures)
    (hL : Assumptions.Literature.OpenLiterature) :
    Statements.MainStatement := by
  intro c
  exact ⟨c.n / 2, hL.even_decomp c, hC.half_ge_two c⟩

end Theory.Formalism.Reduction
