import Core.Defs

/-!
# Constraints — P vs NP

Bundles a decision language together with its NP verification witness so
intermediate lemmas can operate on well-formed NP languages cleanly.
-/

namespace Core.Constraints

/-- A language certified to belong to complexity class NP. -/
structure NPLanguage where
  lang : Core.Defs.DecisionLanguage
  in_np : Core.Defs.InNP lang

end Core.Constraints
