import Assumptions.Conjectures
import Assumptions.Literature
import Theory.Ground.Basic

/-!
# Development — Discharging Open Assumptions

Construct concrete proof terms that satisfy every field of `OpenConjectures`
and `OpenLiterature`. Once all fields are discharged here, the main theorem
becomes completely unconditional.
-/

namespace Theory.Development.MainStep

theorem openConjectures_proved : Assumptions.Conjectures.OpenConjectures where
  half_ge_two := Theory.Ground.Basic.half_ge_two_proved

theorem openLiterature_proved : Assumptions.Literature.OpenLiterature where
  even_decomp := Theory.Ground.Basic.even_decomp_proved

end Theory.Development.MainStep
