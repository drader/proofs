import Core.Defs

/-!
# Ground Theory — Basic Complexity Lemmas (P vs NP)

Establishes foundational polynomial-bound closure properties and constructs
explicit polynomial-time Turing machines for trivial languages (`∅` and `{0,1}*`).
-/

namespace Theory.Ground.Basic

open Core.Defs

/-- Constant functions are polynomially bounded. -/
theorem polyBound_const (k : Nat) : PolyBound (fun _ => k) := by
  refine ⟨k, 0, ?_⟩
  intro n
  simp
  omega

/-- The identity function `n ↦ n` is polynomially bounded. -/
theorem polyBound_id : PolyBound (fun n => n) := by
  refine ⟨1, 1, ?_⟩
  intro n
  simp

/-- Sum of two polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  rcases hf with ⟨c1, d1, h1⟩
  rcases hg with ⟨c2, d2, h2⟩
  refine ⟨2 * (c1 + c2), max d1 d2, ?_⟩
  intro n
  dsimp only
  have hf_n := h1 n
  have hg_n := h2 n
  by_cases hn : n = 0
  · subst hn
    have hpow1 : 0 ^ d1 ≤ 1 := by
      cases d1 with
      | zero => simp
      | succ k => simp
    have hpow2 : 0 ^ d2 ≤ 1 := by
      cases d2 with
      | zero => simp
      | succ k => simp
    have h1' : f 0 ≤ 2 * c1 := by
      have : 0 ^ d1 + 1 ≤ 2 := by omega
      have hmul := Nat.mul_le_mul_left c1 this
      omega
    have h2' : g 0 ≤ 2 * c2 := by
      have : 0 ^ d2 + 1 ≤ 2 := by omega
      have hmul := Nat.mul_le_mul_left c2 this
      omega
    have hge1 : 1 ≤ 0 ^ max d1 d2 + 1 := Nat.le_add_left 1 _
    have hmul : 2 * (c1 + c2) ≤ 2 * (c1 + c2) * (0 ^ max d1 d2 + 1) := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left (2 * (c1 + c2)) hge1
    omega
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hle1 : n ^ d1 ≤ n ^ max d1 d2 :=
      Nat.pow_le_pow_right hpos (Nat.le_max_left d1 d2)
    have hle2 : n ^ d2 ≤ n ^ max d1 d2 :=
      Nat.pow_le_pow_right hpos (Nat.le_max_right d1 d2)
    have hm1 : c1 * (n ^ d1 + 1) ≤ c1 * (n ^ max d1 d2 + 1) :=
      Nat.mul_le_mul_left c1 (Nat.add_le_add_right hle1 1)
    have hm2 : c2 * (n ^ d2 + 1) ≤ c2 * (n ^ max d1 d2 + 1) :=
      Nat.mul_le_mul_left c2 (Nat.add_le_add_right hle2 1)
    have hsum :
        c1 * (n ^ max d1 d2 + 1) + c2 * (n ^ max d1 d2 + 1) =
        (c1 + c2) * (n ^ max d1 d2 + 1) := by
      rw [Nat.add_mul]
    have hdouble :
        (c1 + c2) * (n ^ max d1 d2 + 1) ≤ 2 * (c1 + c2) * (n ^ max d1 d2 + 1) := by
      apply Nat.mul_le_mul_right
      omega
    omega

/-- A 2-state DTM that accepts every input in 0 steps. -/
def acceptAllDTM : DTM where
  numStates := 2
  start := ⟨0, by decide⟩
  accept := ⟨0, by decide⟩
  reject := ⟨1, by decide⟩
  accept_ne_reject := by decide
  transition := fun s sym => (s, sym, Move.stay)

/-- A 2-state DTM that rejects every input in 0 steps. -/
def rejectAllDTM : DTM where
  numStates := 2
  start := ⟨1, by decide⟩
  accept := ⟨0, by decide⟩
  reject := ⟨1, by decide⟩
  accept_ne_reject := by decide
  transition := fun s sym => (s, sym, Move.stay)

/-- The universal language `{0,1}*` belongs to P. -/
theorem univLang_inP : InP (fun _ => True) := by
  refine ⟨acceptAllDTM, fun _ => 0, polyBound_const 0, ?_⟩
  intro x
  constructor
  · rfl
  · constructor
    · intro _; rfl
    · intro _; trivial

/-- The empty language `∅` belongs to P. -/
theorem emptyLang_inP : InP (fun _ => False) := by
  refine ⟨rejectAllDTM, fun _ => 0, polyBound_const 0, ?_⟩
  intro x
  constructor
  · rfl
  · constructor
    · intro h; exact False.elim h
    · intro h; cases h

/-- The universal language `{0,1}*` belongs to NP (using the empty certificate). -/
theorem univLang_inNP : InNP (fun _ => True) := by
  refine ⟨acceptAllDTM, fun _ => 0, fun _ => 0, polyBound_const 0, polyBound_const 0, ?_, ?_⟩
  · intro x w; rfl
  · intro x
    constructor
    · intro _
      exact ⟨[], by simp, rfl⟩
    · intro _; trivial

end Theory.Ground.Basic
