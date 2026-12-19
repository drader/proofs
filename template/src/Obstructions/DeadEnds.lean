import Core.Constraints

/-!
# Obstructions — Dead Ends and Refuted Stronger Claims

Record failed proof strategies and refuted intermediate conjectures as explicit
negations (`¬ P`) or counterexamples. Keeping dead ends formalized prevents
humans and AI agents from rediscovering and retrying broken approaches.
-/

namespace Obstructions.DeadEnds

/-- Example refuted stronger claim: not every admissible input is divisible by 4. -/
theorem divisible_by_four_fails :
    ¬ (∀ c : Core.Constraints.AdmissibleConfig, 4 ∣ c.n) := by
  intro h
  have h6 : 4 ∣ (6 : Nat) := h ⟨6, by decide, ⟨3, rfl⟩⟩
  rcases h6 with ⟨m, hm⟩
  omega

end Obstructions.DeadEnds
