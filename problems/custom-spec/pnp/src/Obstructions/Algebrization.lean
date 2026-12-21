import Core.Defs
import Theory.Ground.Basic
import Obstructions.Relativization
import Obstructions.NaturalProofs

/-!
# Obstructions — Algebrization Barrier (Aaronson–Wigderson, 2009)

Formalizes the algebraic oracle framework and key barrier theorems of
Aaronson–Wigderson (2009) over our concrete `OracleDTM` model
(`Obstructions.Relativization`):

1. **Explicit Multilinear Extension (`mleEval`):**
   - For any oracle `A : Oracle`, arity `n`, and modulus `q ≥ 2`, `mleEval A n q pt`
     evaluates the canonical multilinear polynomial extension
     `Ã_{n,q}(pt) = ∑_{y ∈ {0,1}^n, A(y)=1} ∏_{i<n} eqTerm(q, pt_i, y_i) (mod q)`.
   - `mleEval_boolean`: proves `mleEval A x.length q (embedBool x) = if A x then 1 else 0`
     for all `q ≥ 2` and `x : Bitstring`.
   - `mleEval_disjoint_or`: proves exact additive linearity of `mleEval` on disjoint oracles.
2. **Binary-Encoded Algebraic Extension Oracle (`mleOracle A`):**
   - `mleOracle A (false :: x) = A x` (direct Boolean oracle access to `A`).
   - `mleOracle A (true :: encAlgQuery n q pt k) = Nat.testBit (mleEval A n q pt) k`
     (direct bit-level query access to the multilinear extension `Ã`).
   - Verified round-trip `decAlgQuery_encAlgQuery` and evaluation theorems
     `mleOracle_bool`, `mleOracle_alg`.
3. **Oracle Prefix Simulation (`prefixFalseDTM`):**
   - Explicit `2 * M.numStates`-state oracle machine wrapper simulating any `M^{O₁}`
     on `O₂` whenever `∀ q, O₂ (false :: q) = O₁ q` with `≤ 2 * t + 1` step overhead.
   - `inPOracle_of_embed_false` and `inNPOracle_of_embed_false`.
4. **Algebrization Barrier Theorems for `P` vs `NP`:**
   - `exists_alg_collapse`: `∃ A : Oracle, ∀ L, InNPOracle A L → InPOracle (mleOracle A) L`
     (exact Aaronson–Wigderson barrier showing no algebrizing proof can establish `P ≠ NP`).
   - `exists_alg_separation`: `∃ A : Oracle, ∃ L, InNPOracle (mleOracle A) L ∧ ¬ InPOracle A L`
     (asymmetric algebraic separation via `diagOracle` and `inNPOracle_of_embed_false`;
     the stronger symmetric `NP^A ⊈ P^{Ã}` of AW Theorem 5.2 is noted as a future refinement).
   - `algebrization_barrier`: combined statement of both sides.

Zero `sorry`s, zero custom axioms.
-/

namespace Obstructions.Algebrization

open Core.Defs
open Theory.Ground.Basic
open Obstructions.Relativization
open Obstructions.NaturalProofs

/-! ## Section 1: Canonical Multilinear Extension (`mleEval`) -/

/-- Boolean-to-integer embedding `{false, true}^n → {0, 1}^n`. -/
def embedBool (x : Bitstring) : List Nat :=
  x.map fun b => if b then 1 else 0

/-- Single-coordinate multilinear Lagrange factor modulo `q`:
for `b = true`, returns `a % q`; for `b = false`, returns `(q + 1 - a % q) % q`
(which equals `1 - a (mod q)`). -/
def eqTerm (q a : Nat) (b : Bool) : Nat :=
  if b then a % q else (q + 1 - a % q) % q

theorem eqTerm_boolean (q : Nat) (hq : 2 ≤ q) (x y : Bool) :
    eqTerm q (if x then 1 else 0) y = if x == y then 1 else 0 := by
  unfold eqTerm
  cases x <;> cases y <;> simp only [↓reduceIte, beq_self_eq_true, Bool.false_eq_true]
  · have h0 : 0 % q = 0 := Nat.zero_mod q
    rw [h0, Nat.sub_zero, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.zero_mod q
  · have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_sub_cancel]
    exact Nat.mod_self q
  · exact Nat.mod_eq_of_lt (by omega)

/-- Product of coordinate Lagrange factors `∏_{i} eqTerm q pt_i y_i (mod q)`. -/
def eqProd (q : Nat) : List Nat → Bitstring → Nat
  | [], [] => 1 % q
  | a :: as, b :: bs => (eqTerm q a b * eqProd q as bs) % q
  | _, _ => 0

theorem eqProd_boolean (q : Nat) (hq : 2 ≤ q) (x y : Bitstring) (hlen : x.length = y.length) :
    eqProd q (embedBool x) y = if x == y then 1 else 0 := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      simp only [embedBool, List.map_nil, eqProd, beq_self_eq_true, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
    | cons _ _ => simp at hlen
  | cons bx xs ih =>
    cases y with
    | nil => simp at hlen
    | cons by_ ys =>
      simp only [List.length_cons] at hlen
      change (eqTerm q (if bx then 1 else 0) by_ * eqProd q (embedBool xs) ys) % q = _
      rw [eqTerm_boolean q hq bx by_, ih ys (by omega)]
      cases h1 : (bx == by_) <;> cases h2 : (xs == ys)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · have hbx : bx = by_ := beq_iff_eq.mp h1
        have hxs : xs = ys := beq_iff_eq.mp h2
        subst hbx; subst hxs
        simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_one]
        exact Nat.mod_eq_of_lt (by omega)

/-- Sum of `f y` over a list `ys` modulo `q`. -/
def sumMod (q : Nat) {α : Type} (ys : List α) (f : α → Nat) : Nat :=
  (ys.foldl (fun acc y => acc + f y) 0) % q

private theorem foldl_add_shift {α : Type} (ys : List α) (f : α → Nat) (init : Nat) :
    ys.foldl (fun acc y => acc + f y) init = init + ys.foldl (fun acc y => acc + f y) 0 := by
  induction ys generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f y), ih (f y), Nat.add_assoc]

private theorem foldl_indicator {α : Type} [BEq α] [LawfulBEq α]
    (ys : List α) (x : α) (c : Nat) (hnd : ys.Nodup) (hmem : x ∈ ys) :
    ys.foldl (fun acc y => acc + if x == y then c else 0) 0 = c := by
  induction ys with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [beq_self_eq_true, ↓reduceIte]
      have hzero : ∀ zs : List α, x ∉ zs →
          zs.foldl (fun acc z => acc + if x == z then c else 0) 0 = 0 := by
        intro zs hnot
        induction zs with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.mem_cons, not_or] at hnot
          have hne : (x == z) = false := beq_false_of_ne hnot.1
          simp only [List.foldl_cons, hne]
          exact ihz hnot.2
      rw [hzero ys hnd.1, Nat.add_zero]
    · have hne : (x == y) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ htail))
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hnd.2 htail

private theorem nodup_map_cons {α : Type} (b : α) (l : List (List α)) (h : l.Nodup) :
    (l.map (fun xs => b :: xs)).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2⟩
    rintro ⟨xs, hxs, heq⟩
    have := (List.cons.inj heq).2
    subst this
    exact h.1 hxs

private theorem allInputs_nodup (n : Nat) : (allInputs n).Nodup := by
  induction n with
  | zero => simp [allInputs]
  | succ n ih =>
    simp only [allInputs]
    rw [List.nodup_append]
    refine ⟨nodup_map_cons false _ ih, nodup_map_cons true _ ih, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨xs, _, rfl⟩
    rcases hy with ⟨ys, _, rfl⟩
    cases hxy

/-- Canonical multilinear extension of oracle `A` on `{0, 1}^n` modulo `q`:
`mleEval A n q pt = (∑_{y ∈ {0,1}^n} (if A y then eqProd q pt y else 0)) % q`. -/
def mleEval (A : Oracle) (n q : Nat) (pt : List Nat) : Nat :=
  sumMod q (allInputs n) fun y => if A y then eqProd q pt y else 0

/-- **Multilinear Extension Agreement on the Boolean Hypercube:**
For every oracle `A`, modulus `q ≥ 2`, and bitstring `x`, `mleEval A x.length q (embedBool x)`
recovers `A x` exactly (`1` for `true`, `0` for `false`). -/
theorem mleEval_boolean (A : Oracle) (q : Nat) (hq : 2 ≤ q) (x : Bitstring) :
    mleEval A x.length q (embedBool x) = if A x then 1 else 0 := by
  unfold mleEval sumMod
  have hfn : ∀ y ∈ allInputs x.length,
      (if A y then eqProd q (embedBool x) y else 0) =
      (if x == y then (if A x then 1 else 0) else 0) := by
    intro y hy
    have hlen : x.length = y.length := (allInputs_mem_length x.length y hy).symm
    rw [eqProd_boolean q hq x y hlen]
    cases hxy : (x == y) with
    | false => simp
    | true =>
      have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      simp
  have hfoldCon : ∀ (ys : List Bitstring) (f g : Bitstring → Nat),
      (∀ y ∈ ys, f y = g y) →
      ys.foldl (fun acc y => acc + f y) 0 = ys.foldl (fun acc y => acc + g y) 0 := by
    intro ys f g hfg
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift ys f (f y), foldl_add_shift ys g (g y), hfg y List.mem_cons_self,
        ih (fun z hz => hfg z (List.mem_cons_of_mem y hz))]
  rw [hfoldCon (allInputs x.length) _ _ hfn]
  rw [foldl_indicator (allInputs x.length) x (if A x then 1 else 0)
    (allInputs_nodup x.length) (mem_allInputs_of_length x.length x rfl)]
  cases A x with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_mod q
  | true =>
    simp only [↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

/-- **Additive Linearity of `mleEval` on Disjoint Oracles:**
If `A` and `B` never both return `true` on length-`n` inputs, then
`mleEval (A ∨ B) = (mleEval A + mleEval B) % q`. -/
theorem mleEval_disjoint_or (A B : Oracle) (n q : Nat)
    (hdisj : ∀ y : Bitstring, y.length = n → ¬ (A y = true ∧ B y = true)) (pt : List Nat) :
    mleEval (fun y => A y || B y) n q pt = (mleEval A n q pt + mleEval B n q pt) % q := by
  unfold mleEval sumMod
  rw [← Nat.add_mod]
  congr 1
  have hsum : ∀ (ys : List Bitstring), (∀ y ∈ ys, y.length = n) →
      ys.foldl (fun acc y => acc + if (A y || B y) then eqProd q pt y else 0) 0 =
      ys.foldl (fun acc y => acc + if A y then eqProd q pt y else 0) 0 +
      ys.foldl (fun acc y => acc + if B y then eqProd q pt y else 0) 0 := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift ys (fun y => if (A y || B y) then eqProd q pt y else 0),
          foldl_add_shift ys (fun y => if A y then eqProd q pt y else 0),
          foldl_add_shift ys (fun y => if B y then eqProd q pt y else 0),
          ih (fun z hz => hys z (List.mem_cons_of_mem y hz))]
      have hne := hdisj y (hys y List.mem_cons_self)
      cases hA : A y <;> cases hB : B y
      · simp
      · simp; omega
      · simp; omega
      · exfalso; exact hne ⟨hA, hB⟩
  exact hsum (allInputs n) (allInputs_mem_length n)

/-! ## Section 2: Binary-Encoded Algebraic Extension Oracle (`mleOracle`) -/

/-- Prefix-free encoding of an algebraic query `(n, q, pt, bitIdx)` into a bitstring:
packs `(n, q, bitIdx, encodeNatList pt)` via `pairNat` and encodes in unary. -/
def encAlgQuery (n q : Nat) (pt : List Nat) (bitIdx : Nat) : Bitstring :=
  encUnary (pairNat n (pairNat q (pairNat bitIdx (encodeNatList pt))))

/-- Decode an algebraic query `(n, q, pt, bitIdx)`. -/
def decAlgQuery (bs : Bitstring) : Option (Nat × Nat × List Nat × Nat) :=
  match decUnary bs with
  | some (code, []) =>
    let (n, r1) := unpairNat code
    let (q, r2) := unpairNat r1
    let (bitIdx, r3) := unpairNat r2
    some (n, q, decodeNatList r3, bitIdx)
  | _ => none

private theorem decUnary_encUnary_nil (k : Nat) :
    decUnary (encUnary k) = some (k, []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encUnary, List.replicate_succ, List.cons_append, decUnary]
    change (match decUnary (encUnary k) with
      | none => none
      | some (m, rest) => some (m + 1, rest)) = some (k + 1, [])
    rw [ih]

theorem decAlgQuery_encAlgQuery (n q : Nat) (pt : List Nat) (bitIdx : Nat) :
    decAlgQuery (encAlgQuery n q pt bitIdx) = some (n, q, pt, bitIdx) := by
  unfold decAlgQuery encAlgQuery
  rw [decUnary_encUnary_nil]
  dsimp only
  rw [unpairNat_pairNat]; dsimp only
  rw [unpairNat_pairNat]; dsimp only
  rw [unpairNat_pairNat]; dsimp only
  rw [decodeNatList_encodeNatList]

/-- The **canonical multilinear-extension oracle** `Ã = mleOracle A`:
- On `false :: x`: answers the Boolean oracle query `A x`.
- On `true :: rest`: decodes `(n, q, pt, bitIdx)` and returns `Nat.testBit (mleEval A n q pt) bitIdx`
  (when `2 ≤ q`).
- On `[]` or malformed queries: returns `false`. -/
def mleOracle (A : Oracle) : Oracle
  | [] => false
  | false :: x => A x
  | true :: rest =>
    match decAlgQuery rest with
    | some (n, q, pt, bitIdx) =>
      if 2 ≤ q then Nat.testBit (mleEval A n q pt) bitIdx else false
    | none => false

theorem mleOracle_bool (A : Oracle) (x : Bitstring) :
    mleOracle A (false :: x) = A x := rfl

theorem mleOracle_alg (A : Oracle) (n q : Nat) (hq : 2 ≤ q) (pt : List Nat) (bitIdx : Nat) :
    mleOracle A (true :: encAlgQuery n q pt bitIdx) =
      Nat.testBit (mleEval A n q pt) bitIdx := by
  simp only [mleOracle, decAlgQuery_encAlgQuery, hq, ↓reduceIte]

/-! ## Section 3: Polynomial-Time Oracle Prefix Wrapper (`prefixFalseDTM`) -/

/-- Wraps an `OracleDTM` `M` into a `2 * M.numStates`-state machine `prefixFalseDTM M`
that prepends `false` to every oracle query buffer before querying.
Whenever `∀ q, O₂ (false :: q) = O₁ q`, `prefixFalseDTM M` with oracle `O₂`
simulates `M` with oracle `O₁` in at most `2 * t + 1` steps. -/
def prefixFalseDTM (M : OracleDTM) : OracleDTM where
  numStates := 2 * M.numStates
  start := ⟨M.numStates + M.start.val, by have := M.start.isLt; omega⟩
  accept := ⟨M.accept.val, by have := M.accept.isLt; omega⟩
  reject := ⟨M.reject.val, by have := M.reject.isLt; omega⟩
  accept_ne_reject := fun h => M.accept_ne_reject (Fin.ext (congrArg (Fin.val (n := 2 * M.numStates)) h))
  transition := fun s sym =>
    if hs : s.val < M.numStates then
      match M.transition ⟨s.val, hs⟩ sym with
      | .step next write dir qWrite =>
        .step ⟨next.val, by have := next.isLt; omega⟩ write dir qWrite
      | .query onTrue onFalse =>
        .query ⟨M.numStates + onTrue.val, by have := onTrue.isLt; omega⟩
               ⟨M.numStates + onFalse.val, by have := onFalse.isLt; omega⟩
    else
      .step ⟨s.val - M.numStates, by have := s.isLt; omega⟩ sym Move.stay (some false)

private def activeSt (M : OracleDTM) (s : Fin M.numStates) : Fin (prefixFalseDTM M).numStates :=
  ⟨s.val, by have := s.isLt; dsimp [prefixFalseDTM]; omega⟩

private def prepSt (M : OracleDTM) (s : Fin M.numStates) : Fin (prefixFalseDTM M).numStates :=
  ⟨M.numStates + s.val, by have := s.isLt; dsimp [prefixFalseDTM]; omega⟩

private theorem prep_step_active (M : OracleDTM) (O₂ : Oracle) (s : Fin M.numStates) (w : Tape) :
    stepOracle (prefixFalseDTM M) O₂ { state := prepSt M s, work := w, qBuf := [] } =
    { state := activeSt M s, work := w, qBuf := [false] } := by
  unfold stepOracle
  have hneA : prepSt M s ≠ (prefixFalseDTM M).accept := by
    intro h
    have hv := congrArg Fin.val h
    have hlt := M.accept.isLt
    dsimp [prepSt, prefixFalseDTM] at hv
    omega
  have hneR : prepSt M s ≠ (prefixFalseDTM M).reject := by
    intro h
    have hv := congrArg Fin.val h
    have hlt := M.reject.isLt
    dsimp [prepSt, prefixFalseDTM] at hv
    omega
  have hcond : ¬ (prepSt M s = (prefixFalseDTM M).accept ∨ prepSt M s = (prefixFalseDTM M).reject) :=
    fun h => h.elim hneA hneR
  simp only [hcond, ↓reduceIte]
  have hnotlt : ¬ (prepSt M s).val < M.numStates := by
    dsimp [prepSt]; omega
  dsimp [prefixFalseDTM]
  simp only [hnotlt, ↓reduceDIte]
  cases w with
  | mk l h r =>
    simp only [moveTape]
    congr 1
    apply Fin.ext
    dsimp [activeSt, prepSt]
    omega

private theorem prefixFalseDTM_sim_step (M : OracleDTM) (O₁ O₂ : Oracle)
    (hemb : ∀ q : Bitstring, O₂ (false :: q) = O₁ q) (cfg : OracleConfig M) :
    ∃ k : Nat, k ≤ 2 ∧
      runOracle (prefixFalseDTM M) O₂ k
        { state := activeSt M cfg.state, work := cfg.work, qBuf := false :: cfg.qBuf } =
      { state := activeSt M (stepOracle M O₁ cfg).state,
        work := (stepOracle M O₁ cfg).work,
        qBuf := false :: (stepOracle M O₁ cfg).qBuf } := by
  by_cases hhalt : cfg.state = M.accept ∨ cfg.state = M.reject
  · refine ⟨0, by omega, ?_⟩
    unfold stepOracle
    simp only [hhalt, ↓reduceIte, runOracle]
  · have hhalt' : ¬ (activeSt M cfg.state = (prefixFalseDTM M).accept ∨
                     activeSt M cfg.state = (prefixFalseDTM M).reject) := by
      intro h
      apply hhalt
      rcases h with hA | hR
      · left; have hv := congrArg Fin.val hA; exact Fin.ext hv
      · right; have hv := congrArg Fin.val hR; exact Fin.ext hv
    have hlt : (activeSt M cfg.state).val < M.numStates := cfg.state.isLt
    cases htr : M.transition cfg.state cfg.work.head with
    | step next write dir qWrite =>
      refine ⟨1, by omega, ?_⟩
      simp only [runOracle]
      unfold stepOracle
      simp only [hhalt, hhalt', ↓reduceIte, htr]
      dsimp only [prefixFalseDTM]
      simp only [hlt, ↓reduceDIte]
      rw [show (⟨(activeSt M cfg.state).val, hlt⟩ : Fin M.numStates) = cfg.state from Fin.ext rfl, htr]
      cases qWrite <;> rfl
    | query onTrue onFalse =>
      refine ⟨2, by omega, ?_⟩
      simp only [runOracle]
      have hstep1 : stepOracle (prefixFalseDTM M) O₂
          { state := activeSt M cfg.state, work := cfg.work, qBuf := false :: cfg.qBuf } =
          { state := prepSt M (if O₁ cfg.qBuf then onTrue else onFalse),
            work := cfg.work, qBuf := [] } := by
        unfold stepOracle
        simp only [hhalt', ↓reduceIte]
        dsimp only [prefixFalseDTM]
        simp only [hlt, ↓reduceDIte]
        rw [show (⟨(activeSt M cfg.state).val, hlt⟩ : Fin M.numStates) = cfg.state from Fin.ext rfl,
          htr, hemb]
        cases O₁ cfg.qBuf <;> rfl
      rw [hstep1, prep_step_active]
      unfold stepOracle
      simp only [hhalt, ↓reduceIte, htr]

private theorem prefixFalseDTM_sim (M : OracleDTM) (O₁ O₂ : Oracle)
    (hemb : ∀ q : Bitstring, O₂ (false :: q) = O₁ q) (t : Nat) (cfg : OracleConfig M) :
    ∃ k : Nat, k ≤ 2 * t ∧
      runOracle (prefixFalseDTM M) O₂ k
        { state := activeSt M cfg.state, work := cfg.work, qBuf := false :: cfg.qBuf } =
      { state := activeSt M (runOracle M O₁ t cfg).state,
        work := (runOracle M O₁ t cfg).work,
        qBuf := false :: (runOracle M O₁ t cfg).qBuf } := by
  induction t generalizing cfg with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ t ih =>
    obtain ⟨k1, hk1, h1⟩ := prefixFalseDTM_sim_step M O₁ O₂ hemb cfg
    obtain ⟨k2, hk2, h2⟩ := ih (stepOracle M O₁ cfg)
    refine ⟨k1 + k2, by omega, ?_⟩
    rw [runOracle_add, h1, h2]
    rfl

private theorem prefixFalseDTM_run_from_init (M : OracleDTM) (O₁ O₂ : Oracle)
    (hemb : ∀ q : Bitstring, O₂ (false :: q) = O₁ q) (t : Nat) (x : Bitstring)
    (hHalt : oracleHaltsIn M O₁ t x = true) :
    oracleHaltsIn (prefixFalseDTM M) O₂ (2 * t + 1) x = true ∧
    oracleAcceptsIn (prefixFalseDTM M) O₂ (2 * t + 1) x = oracleAcceptsIn M O₁ t x := by
  obtain ⟨k, hk, hsim⟩ := prefixFalseDTM_sim M O₁ O₂ hemb t (initOracleConfig M x)
  have hreach : runOracle (prefixFalseDTM M) O₂ (1 + k) (initOracleConfig (prefixFalseDTM M) x) =
      { state := activeSt M (runOracle M O₁ t (initOracleConfig M x)).state,
        work := (runOracle M O₁ t (initOracleConfig M x)).work,
        qBuf := false :: (runOracle M O₁ t (initOracleConfig M x)).qBuf } := by
    rw [runOracle_add]
    have h1 : runOracle (prefixFalseDTM M) O₂ 1 (initOracleConfig (prefixFalseDTM M) x) =
        { state := activeSt M M.start, work := initTape x, qBuf := [false] } := by
      simp only [runOracle]
      exact prep_step_active M O₂ M.start (initTape x)
    rw [h1]
    exact hsim
  have hHaltK : oracleHaltsIn (prefixFalseDTM M) O₂ (1 + k) x = true := by
    unfold oracleHaltsIn at hHalt ⊢
    rw [hreach]
    simp only [Bool.or_eq_true, beq_iff_eq] at hHalt ⊢
    rcases hHalt with hA | hR
    · left; apply Fin.ext; dsimp [activeSt, prefixFalseDTM]; exact congrArg Fin.val hA
    · right; apply Fin.ext; dsimp [activeSt, prefixFalseDTM]; exact congrArg Fin.val hR
  have hmono := oracleHaltsIn_mono (prefixFalseDTM M) O₂ (1 + k) (2 * t + 1) x (by omega) hHaltK
  refine ⟨hmono.1, ?_⟩
  rw [hmono.2]
  unfold oracleAcceptsIn
  rw [hreach]
  cases hA : (runOracle M O₁ t (initOracleConfig M x)).state == M.accept with
  | true =>
    have heq : (runOracle M O₁ t (initOracleConfig M x)).state = M.accept := beq_iff_eq.mp hA
    simp only [beq_iff_eq]
    apply Fin.ext
    dsimp [activeSt, prefixFalseDTM]
    exact congrArg Fin.val heq
  | false =>
    have hne : (runOracle M O₁ t (initOracleConfig M x)).state ≠ M.accept := by
      intro h; rw [beq_iff_eq.mpr h] at hA; cases hA
    simp only [beq_eq_false_iff_ne]
    intro h
    have hv := congrArg Fin.val h
    exact hne (Fin.ext hv)

/-- **Oracle Embedding Transfer for `P`:**
If `O₁` embeds into `O₂` via `false`-prefixing (`∀ q, O₂ (false :: q) = O₁ q`),
then `P^{O₁} ⊆ P^{O₂}`. -/
theorem inPOracle_of_embed_false {O₁ O₂ : Oracle}
    (hemb : ∀ q : Bitstring, O₂ (false :: q) = O₁ q)
    {L : DecisionLanguage} (hP : InPOracle O₁ L) : InPOracle O₂ L := by
  obtain ⟨M, c, d, hDec⟩ := hP
  refine ⟨prefixFalseDTM M, 2 * c + 1, d, ?_⟩
  intro x
  obtain ⟨hHalt, hIff⟩ := hDec x
  have hsim := prefixFalseDTM_run_from_init M O₁ O₂ hemb (c * (x.length ^ d + 1)) x hHalt
  have hle : 2 * (c * (x.length ^ d + 1)) + 1 ≤ (2 * c + 1) * (x.length ^ d + 1) := by
    have hpos : 1 ≤ x.length ^ d + 1 := by omega
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hmono := oracleHaltsIn_mono (prefixFalseDTM M) O₂
    (2 * (c * (x.length ^ d + 1)) + 1) ((2 * c + 1) * (x.length ^ d + 1)) x hle hsim.1
  refine ⟨hmono.1, ?_⟩
  dsimp only
  rw [hmono.2, hsim.2]
  exact hIff

/-- **Oracle Embedding Transfer for `NP`:**
If `O₁` embeds into `O₂` via `false`-prefixing (`∀ q, O₂ (false :: q) = O₁ q`),
then `NP^{O₁} ⊆ NP^{O₂}`. -/
theorem inNPOracle_of_embed_false {O₁ O₂ : Oracle}
    (hemb : ∀ q : Bitstring, O₂ (false :: q) = O₁ q)
    {L : DecisionLanguage} (hNP : InNPOracle O₁ L) : InNPOracle O₂ L := by
  obtain ⟨V, cT, dT, cP, dP, hHalts, hChar⟩ := hNP
  refine ⟨prefixFalseDTM V, 2 * cT + 1, dT, cP, dP, ?_, ?_⟩
  · intro x w
    have hH := hHalts x w
    have hsim := prefixFalseDTM_run_from_init V O₁ O₂ hemb
      (cT * ((encodePair x w).length ^ dT + 1)) (encodePair x w) hH
    have hle : 2 * (cT * ((encodePair x w).length ^ dT + 1)) + 1 ≤
        (2 * cT + 1) * ((encodePair x w).length ^ dT + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    exact (oracleHaltsIn_mono (prefixFalseDTM V) O₂ _ _ _ hle hsim.1).1
  · intro x
    rw [hChar x]
    constructor
    · rintro ⟨w, hwLen, hwAcc⟩
      refine ⟨w, hwLen, ?_⟩
      have hH := hHalts x w
      have hsim := prefixFalseDTM_run_from_init V O₁ O₂ hemb
        (cT * ((encodePair x w).length ^ dT + 1)) (encodePair x w) hH
      have hle : 2 * (cT * ((encodePair x w).length ^ dT + 1)) + 1 ≤
          (2 * cT + 1) * ((encodePair x w).length ^ dT + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
      have hmono := oracleHaltsIn_mono (prefixFalseDTM V) O₂ _ _ _ hle hsim.1
      rw [hmono.2, hsim.2, hwAcc]
    · rintro ⟨w, hwLen, hwAcc⟩
      refine ⟨w, hwLen, ?_⟩
      have hH := hHalts x w
      have hsim := prefixFalseDTM_run_from_init V O₁ O₂ hemb
        (cT * ((encodePair x w).length ^ dT + 1)) (encodePair x w) hH
      have hle : 2 * (cT * ((encodePair x w).length ^ dT + 1)) + 1 ≤
          (2 * cT + 1) * ((encodePair x w).length ^ dT + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
      have hmono := oracleHaltsIn_mono (prefixFalseDTM V) O₂ _ _ _ hle hsim.1
      rw [hmono.2, hsim.2] at hwAcc
      exact hwAcc

/-! ## Section 4: Aaronson–Wigderson Algebrization Barrier Theorems -/

/-- **Algebrizing Collapse (Aaronson–Wigderson, 2009):**
There exists an oracle `A` such that `NP^A ⊆ P^{Ã}`, where `Ã = mleOracle A` is the
canonical multilinear extension of `A`. Consequently, no algebrizing proof technique
can separate `P` from `NP`. -/
theorem exists_alg_collapse :
    ∃ A : Oracle, ∀ L : DecisionLanguage,
      InNPOracle A L → InPOracle (mleOracle A) L := by
  obtain ⟨A, hEq⟩ := exists_oracle_P_eq_NP
  refine ⟨A, fun L hNP => ?_⟩
  exact inPOracle_of_embed_false (mleOracle_bool A) (hEq L hNP)

/-- **Asymmetric Algebraic Separation:**
There exists an oracle `A` and a language `L` with `L ∈ NP^{Ã}` yet `L ∉ P^A`,
where `Ã = mleOracle A` is the canonical multilinear extension of `A`. -/
theorem exists_alg_separation :
    ∃ A : Oracle, ∃ L : DecisionLanguage,
      InNPOracle (mleOracle A) L ∧ ¬ InPOracle A L := by
  obtain ⟨A, hNeq⟩ := exists_oracle_P_neq_NP
  have hex : ∃ L : DecisionLanguage, InNPOracle A L ∧ ¬ InPOracle A L := by
    by_cases h : ∃ L : DecisionLanguage, InNPOracle A L ∧ ¬ InPOracle A L
    · exact h
    · exfalso
      apply hNeq
      intro L hNP
      by_cases hP : InPOracle A L
      · exact hP
      · exfalso; exact h ⟨L, hNP, hP⟩
  obtain ⟨L, hNP, hNotP⟩ := hex
  exact ⟨A, L, inNPOracle_of_embed_false (mleOracle_bool A) hNP, hNotP⟩

/-- **Combined Algebrization Barrier for `P` vs `NP`:**
Simultaneously establishes algebrizing collapse (`∃ A, NP^A ⊆ P^{Ã}`) and
asymmetric algebraic separation (`∃ A, NP^{Ã} ⊈ P^A`) over the canonical
multilinear extension `mleOracle`. -/
theorem algebrization_barrier :
    (∃ A : Oracle, ∀ L : DecisionLanguage, InNPOracle A L → InPOracle (mleOracle A) L) ∧
    (∃ A : Oracle, ∃ L : DecisionLanguage, InNPOracle (mleOracle A) L ∧ ¬ InPOracle A L) :=
  ⟨exists_alg_collapse, exists_alg_separation⟩

end Obstructions.Algebrization
