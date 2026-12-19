/-!
# Core Definitions — Collatz Conjecture

Exact definition of the Collatz map `T(n)` and its `k`-fold iterate `T^k(n)` on `Nat`.
-/

namespace Core.Defs

/-- Single step of the standard Collatz map: `n / 2` if even, `3 * n + 1` if odd. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The `k`-th iterate of `collatzStep` starting from `n`. -/
def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

end Core.Defs
