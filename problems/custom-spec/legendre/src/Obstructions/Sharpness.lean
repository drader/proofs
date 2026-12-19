import Core.Defs

/-!
# Obstructions — Boundary Sharpness (Legendre's Conjecture)

Shows `0 < n` is necessary: there is no natural number strictly between `0^2 = 0` and `1^2 = 1`.
-/

namespace Obstructions.Sharpness

theorem zero_has_no_prime_between_squares : ¬ Core.Defs.HasPrimeBetweenSquares 0 := by
  rintro ⟨p, h0, h1, _⟩
  omega

end Obstructions.Sharpness
