import Mathlib.NumberTheory.FLT.Basic

/-!
# Core Definitions — Fermat's Last Theorem

Primary definitions (`FermatLastTheorem`, `FermatLastTheoremFor`) come directly
from Mathlib (`Mathlib.NumberTheory.FLT.Basic`).
-/

namespace Core.Defs

/-- Exponents `n ≥ 3` in the classical statement of Fermat's Last Theorem. -/
abbrev FLTExponent := { n : Nat // 3 ≤ n }

end Core.Defs
