import Core.Constraints

/-!
# Ground Theory — Basic Lemmas

Keep individual theory files small (~100–250 lines) and focused on a single
mathematical idea, with file paths matching namespaces 1-to-1.
-/

namespace Theory.Ground.Basic

private theorem nat_half_ge_two {n : Nat} (h : 4 ≤ n) : 2 ≤ n / 2 := by
  omega

private theorem nat_even_decomp {n k : Nat} (h : n = 2 * k) : n = 2 * (n / 2) := by
  omega

theorem half_ge_two_proved (c : Core.Constraints.AdmissibleConfig) :
    2 ≤ c.n / 2 :=
  nat_half_ge_two c.lower_bound

theorem even_decomp_proved (c : Core.Constraints.AdmissibleConfig) :
    c.n = 2 * (c.n / 2) := by
  rcases c.is_even with ⟨k, hk⟩
  exact nat_even_decomp hk

end Theory.Ground.Basic
