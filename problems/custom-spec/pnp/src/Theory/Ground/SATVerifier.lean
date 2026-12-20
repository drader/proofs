import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions
import Theory.Ground.SAT
import Theory.Ground.SymDTM

/-!
# Ground Theory — Polynomial-Time 3-SAT Verifier (`3-SAT ∈ NP`)

Constructs an explicit 8-symbol `SymDTM` verifier `satVerifier` for `ThreeSATLang`
and proves `threeSAT_inNP : InNP ThreeSATLang` via `Theory.Ground.SymDTM.symDTM_inNP`.

## Algorithm Overview
On input `encodePair x w = (x.flatMap fun b => [b, b]) ++ [false, true] ++ w`:
1. **Pass 0 (`p0`..`p0_rewind`)**: Scans `x`'s doubled bits left-to-right, overwrites the
   unique `[b0, b1]` pair delimiter with `[sep, sep]`, and rewinds to index `0`.
2. **Pass 1 (`cnf_tag`, `clause_tag`, `lit_pol`, `skip_nat`, `eval_nat`)**:
   Parses `encodeCNF φ` directly over the doubled bits of `x`, enforcing `Is3CNF φ`
   (at most 3 literals per clause) and exact termination at `[sep, sep]`.
   When a clause is not yet satisfied, `eval_nat` counts the unary variable index `v`
   by shuttling between `x` (bookmarked with `c1`/`c0`) and `w` (marking visited witness
   bits `b0/b1 → m0/m1`), reads `w.getD v false`, and restores all witness marks before
   continuing.
-/

namespace Theory.Ground.SATVerifier

open Core.Defs
open Theory.Ground.Basic
open Theory.Ground.PSubsetNP
open Theory.Ground.Reductions
open Theory.Ground.SAT
open Theory.Ground.SymDTM

/-! ## Verifier State Machine (`VState`) -/

/-- Structured state space of the 8-symbol 3-SAT verifier (126 states). -/
inductive VState where
  | accept
  | reject
  | p0
  | p0_saw0
  | p0_saw1
  | p0_markSep
  | p0_rewind
  | cnf_tag
  | cnf_end_2
  | cnf_check_sep
  | cnf_clause_2
  | clause_tag (cnt : Fin 4) (sat : Bool)
  | clause_end_2 (sat : Bool)
  | clause_lit_2 (cnt : Fin 3) (sat : Bool)
  | lit_pol (cnt : Fin 3) (sat : Bool)
  | lit_pol_2 (cnt : Fin 3) (sat : Bool) (neg : Bool)
  | skip_nat (cnt : Fin 3)
  | skip_nat_one (cnt : Fin 3)
  | skip_nat_end (cnt : Fin 3)
  | eval_nat (cnt : Fin 3) (neg : Bool)
  | eval_nat_one (cnt : Fin 3) (neg : Bool)
  | go_sep_mark (cnt : Fin 3) (neg : Bool)
  | skip_sep2_mark (cnt : Fin 3) (neg : Bool)
  | mark_w (cnt : Fin 3) (neg : Bool)
  | back_c1 (cnt : Fin 3) (neg : Bool)
  | eval_nat_end (cnt : Fin 3) (neg : Bool)
  | go_sep_read (cnt : Fin 3) (neg : Bool)
  | skip_sep2_read (cnt : Fin 3) (neg : Bool)
  | read_w (cnt : Fin 3) (neg : Bool)
  | unmark_w (cnt : Fin 3) (sat' : Bool)
  | back_c0 (cnt : Fin 3) (sat' : Bool)
  deriving DecidableEq, Repr

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def n2b (n : Nat) : Bool := n != 0

/-- Total number of `VState` states. -/
abbrev vNumStates : Nat := 126

/-- Bijective index encoding `VState → Nat`. -/
def vToNat : VState → Nat
  | .accept => 0
  | .reject => 1
  | .p0 => 2
  | .p0_saw0 => 3
  | .p0_saw1 => 4
  | .p0_markSep => 5
  | .p0_rewind => 6
  | .cnf_tag => 7
  | .cnf_end_2 => 8
  | .cnf_check_sep => 9
  | .cnf_clause_2 => 10
  | .clause_tag c s => 11 + c.val * 2 + b2n s
  | .clause_end_2 s => 19 + b2n s
  | .clause_lit_2 c s => 21 + c.val * 2 + b2n s
  | .lit_pol c s => 27 + c.val * 2 + b2n s
  | .lit_pol_2 c s n => 33 + c.val * 4 + b2n s * 2 + b2n n
  | .skip_nat c => 45 + c.val
  | .skip_nat_one c => 48 + c.val
  | .skip_nat_end c => 51 + c.val
  | .eval_nat c n => 54 + c.val * 2 + b2n n
  | .eval_nat_one c n => 60 + c.val * 2 + b2n n
  | .go_sep_mark c n => 66 + c.val * 2 + b2n n
  | .skip_sep2_mark c n => 72 + c.val * 2 + b2n n
  | .mark_w c n => 78 + c.val * 2 + b2n n
  | .back_c1 c n => 84 + c.val * 2 + b2n n
  | .eval_nat_end c n => 90 + c.val * 2 + b2n n
  | .go_sep_read c n => 96 + c.val * 2 + b2n n
  | .skip_sep2_read c n => 102 + c.val * 2 + b2n n
  | .read_w c n => 108 + c.val * 2 + b2n n
  | .unmark_w c s => 114 + c.val * 2 + b2n s
  | .back_c0 c s => 120 + c.val * 2 + b2n s

theorem vToNat_lt (s : VState) : vToNat s < vNumStates := by
  cases s with
  | accept | reject | p0 | p0_saw0 | p0_saw1 | p0_markSep | p0_rewind
  | cnf_tag | cnf_end_2 | cnf_check_sep | cnf_clause_2 =>
    dsimp [vToNat, vNumStates]; omega
  | clause_tag c s =>
    have := c.isLt; cases s <;> dsimp [vToNat, b2n, vNumStates] <;> omega
  | clause_end_2 s =>
    cases s <;> dsimp [vToNat, b2n, vNumStates] <;> omega
  | clause_lit_2 c s | lit_pol c s =>
    have := c.isLt; cases s <;> dsimp [vToNat, b2n, vNumStates] <;> omega
  | lit_pol_2 c s n =>
    have := c.isLt; cases s <;> cases n <;> dsimp [vToNat, b2n, vNumStates] <;> omega
  | skip_nat c | skip_nat_one c | skip_nat_end c =>
    have := c.isLt; dsimp [vToNat, vNumStates]; omega
  | eval_nat c n | eval_nat_one c n | go_sep_mark c n | skip_sep2_mark c n
  | mark_w c n | back_c1 c n | eval_nat_end c n | go_sep_read c n
  | skip_sep2_read c n | read_w c n | unmark_w c n | back_c0 c n =>
    have := c.isLt; cases n <;> dsimp [vToNat, b2n, vNumStates] <;> omega

/-- Inverse index decoding `Nat → VState` (balanced dispatch for fast reduction). -/
def vFromNat (k : Nat) : VState :=
  if h54 : k < 54 then
    if k < 11 then
      match k with
      | 0 => .accept
      | 1 => .reject
      | 2 => .p0
      | 3 => .p0_saw0
      | 4 => .p0_saw1
      | 5 => .p0_markSep
      | 6 => .p0_rewind
      | 7 => .cnf_tag
      | 8 => .cnf_end_2
      | 9 => .cnf_check_sep
      | _ => .cnf_clause_2
    else if h : k < 19 then
      let r := k - 11
      .clause_tag ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if k < 21 then
      .clause_end_2 (n2b (k - 19))
    else if h : k < 27 then
      let r := k - 21
      .clause_lit_2 ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 33 then
      let r := k - 27
      .lit_pol ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 45 then
      let r := k - 33
      .lit_pol_2 ⟨r / 4, by omega⟩ (n2b ((r % 4) / 2)) (n2b (r % 2))
    else if h : k < 48 then
      .skip_nat ⟨k - 45, by omega⟩
    else if h : k < 51 then
      .skip_nat_one ⟨k - 48, by omega⟩
    else
      .skip_nat_end ⟨k - 51, by omega⟩
  else if h90 : k < 90 then
    if h : k < 60 then
      let r := k - 54
      .eval_nat ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 66 then
      let r := k - 60
      .eval_nat_one ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 72 then
      let r := k - 66
      .go_sep_mark ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 78 then
      let r := k - 72
      .skip_sep2_mark ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 84 then
      let r := k - 78
      .mark_w ⟨r / 2, by omega⟩ (n2b (r % 2))
    else
      let r := k - 84
      .back_c1 ⟨r / 2, by omega⟩ (n2b (r % 2))
  else if h126 : k < 126 then
    if h : k < 96 then
      let r := k - 90
      .eval_nat_end ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 102 then
      let r := k - 96
      .go_sep_read ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 108 then
      let r := k - 102
      .skip_sep2_read ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 114 then
      let r := k - 108
      .read_w ⟨r / 2, by omega⟩ (n2b (r % 2))
    else if h : k < 120 then
      let r := k - 114
      .unmark_w ⟨r / 2, by omega⟩ (n2b (r % 2))
    else
      let r := k - 120
      .back_c0 ⟨r / 2, by omega⟩ (n2b (r % 2))
  else .reject

private theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

theorem vFromNat_vToNat (s : VState) : vFromNat (vToNat s) = s := by
  cases s with
  | accept | reject | p0 | p0_saw0 | p0_saw1 | p0_markSep | p0_rewind
  | cnf_tag | cnf_end_2 | cnf_check_sep | cnf_clause_2 => decide
  | clause_tag c s =>
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> cases s <;> decide
  | clause_end_2 s =>
    cases s <;> simp [vFromNat, vToNat, b2n, n2b]
  | clause_lit_2 c s | lit_pol c s =>
    rcases fin3_cases c with rfl | rfl | rfl <;> cases s <;> simp [vFromNat, vToNat, b2n, n2b]
  | lit_pol_2 c s n =>
    rcases fin3_cases c with rfl | rfl | rfl <;> cases s <;> cases n <;> simp [vFromNat, vToNat, b2n, n2b]
  | skip_nat c | skip_nat_one c | skip_nat_end c =>
    rcases fin3_cases c with rfl | rfl | rfl <;> simp [vFromNat, vToNat]
  | eval_nat c n | eval_nat_one c n | go_sep_mark c n | skip_sep2_mark c n
  | mark_w c n | back_c1 c n | eval_nat_end c n | go_sep_read c n
  | skip_sep2_read c n | read_w c n | unmark_w c n | back_c0 c n =>
    rcases fin3_cases c with rfl | rfl | rfl <;> cases n <;> simp [vFromNat, vToNat, b2n, n2b]

/-- Transition function of the 8-symbol 3-SAT verifier. -/
def vTrans (s : VState) (sym : Sym) : VState × Sym × Move :=
  match s with
  | .accept => (.accept, sym, .stay)
  | .reject => (.reject, sym, .stay)
  -- Pass 0: find delimiter [b0, b1], overwrite with [sep, sep], rewind to start
  | .p0 =>
    match sym with
    | .b0 => (.p0_saw0, .b0, .right)
    | .b1 => (.p0_saw1, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .p0_saw0 =>
    match sym with
    | .b0 => (.p0, .b0, .right)
    | .b1 => (.p0_markSep, .sep, .left)
    | _   => (.reject, sym, .stay)
  | .p0_saw1 =>
    match sym with
    | .b1 => (.p0, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .p0_markSep =>
    (.p0_rewind, .sep, .left)
  | .p0_rewind =>
    match sym with
    | .b0 => (.p0_rewind, .b0, .left)
    | .b1 => (.p0_rewind, .b1, .left)
    | .blank => (.cnf_tag, .blank, .right)
    | _ => (.reject, sym, .stay)
  -- CNF loop
  | .cnf_tag =>
    match sym with
    | .b0 => (.cnf_end_2, .b0, .right)
    | .b1 => (.cnf_clause_2, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .cnf_end_2 =>
    match sym with
    | .b0 => (.cnf_check_sep, .b0, .right)
    | _   => (.reject, sym, .stay)
  | .cnf_check_sep =>
    match sym with
    | .sep => (.accept, .sep, .stay)
    | _    => (.reject, sym, .stay)
  | .cnf_clause_2 =>
    match sym with
    | .b1 => (.clause_tag ⟨0, by decide⟩ false, .b1, .right)
    | _   => (.reject, sym, .stay)
  -- Clause loop
  | .clause_tag cnt sat =>
    match sym with
    | .b0 => (.clause_end_2 sat, .b0, .right)
    | .b1 =>
      if h : cnt.val < 3 then
        (.clause_lit_2 ⟨cnt.val, h⟩ sat, .b1, .right)
      else
        (.reject, .b1, .stay)
    | _ => (.reject, sym, .stay)
  | .clause_end_2 sat =>
    match sym with
    | .b0 =>
      if sat then (.cnf_tag, .b0, .right)
      else (.reject, .b0, .stay)
    | _ => (.reject, sym, .stay)
  | .clause_lit_2 cnt sat =>
    match sym with
    | .b1 => (.lit_pol cnt sat, .b1, .right)
    | _   => (.reject, sym, .stay)
  -- Literal polarity
  | .lit_pol cnt sat =>
    match sym with
    | .b0 => (.lit_pol_2 cnt sat false, .b0, .right)
    | .b1 => (.lit_pol_2 cnt sat true, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .lit_pol_2 cnt sat neg =>
    match neg, sym with
    | false, .b0 =>
      if sat then (.skip_nat cnt, .b0, .right)
      else (.eval_nat cnt false, .b0, .right)
    | true, .b1 =>
      if sat then (.skip_nat cnt, .b1, .right)
      else (.eval_nat cnt true, .b1, .right)
    | _, _ => (.reject, sym, .stay)
  -- Skip unary nat when clause is already satisfied
  | .skip_nat cnt =>
    match sym with
    | .b0 => (.skip_nat_end cnt, .b0, .right)
    | .b1 => (.skip_nat_one cnt, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .skip_nat_one cnt =>
    match sym with
    | .b1 => (.skip_nat cnt, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .skip_nat_end cnt =>
    match sym with
    | .b0 => (.clause_tag ⟨cnt.val + 1, by omega⟩ true, .b0, .right)
    | _   => (.reject, sym, .stay)
  -- Evaluate unary nat against witness w when clause is not yet satisfied
  | .eval_nat cnt neg =>
    match sym with
    | .b0 => (.eval_nat_end cnt neg, .b0, .right)
    | .b1 => (.eval_nat_one cnt neg, .b1, .right)
    | _   => (.reject, sym, .stay)
  | .eval_nat_one cnt neg =>
    match sym with
    | .b1 => (.go_sep_mark cnt neg, .c1, .right)
    | _   => (.reject, sym, .stay)
  | .go_sep_mark cnt neg =>
    match sym with
    | .sep => (.skip_sep2_mark cnt neg, .sep, .right)
    | .b0  => (.go_sep_mark cnt neg, .b0, .right)
    | .b1  => (.go_sep_mark cnt neg, .b1, .right)
    | _    => (.reject, sym, .stay)
  | .skip_sep2_mark cnt neg =>
    match sym with
    | .sep => (.mark_w cnt neg, .sep, .right)
    | _    => (.reject, sym, .stay)
  | .mark_w cnt neg =>
    match sym with
    | .m0    => (.mark_w cnt neg, .m0, .right)
    | .m1    => (.mark_w cnt neg, .m1, .right)
    | .b0    => (.back_c1 cnt neg, .m0, .left)
    | .b1    => (.back_c1 cnt neg, .m1, .left)
    | .blank => (.back_c1 cnt neg, .blank, .left)
    | _      => (.reject, sym, .stay)
  | .back_c1 cnt neg =>
    match sym with
    | .c1  => (.eval_nat cnt neg, .b1, .right)
    | .b0  => (.back_c1 cnt neg, .b0, .left)
    | .b1  => (.back_c1 cnt neg, .b1, .left)
    | .sep => (.back_c1 cnt neg, .sep, .left)
    | .m0  => (.back_c1 cnt neg, .m0, .left)
    | .m1  => (.back_c1 cnt neg, .m1, .left)
    | _    => (.reject, sym, .stay)
  | .eval_nat_end cnt neg =>
    match sym with
    | .b0 => (.go_sep_read cnt neg, .c0, .right)
    | _   => (.reject, sym, .stay)
  | .go_sep_read cnt neg =>
    match sym with
    | .sep => (.skip_sep2_read cnt neg, .sep, .right)
    | .b0  => (.go_sep_read cnt neg, .b0, .right)
    | .b1  => (.go_sep_read cnt neg, .b1, .right)
    | _    => (.reject, sym, .stay)
  | .skip_sep2_read cnt neg =>
    match sym with
    | .sep => (.read_w cnt neg, .sep, .right)
    | _    => (.reject, sym, .stay)
  | .read_w cnt neg =>
    match sym with
    | .m0    => (.read_w cnt neg, .m0, .right)
    | .m1    => (.read_w cnt neg, .m1, .right)
    | .b1    => (.unmark_w cnt (!neg), .b1, .left)
    | .b0    => (.unmark_w cnt neg, .b0, .left)
    | .blank => (.unmark_w cnt neg, .blank, .left)
    | _      => (.reject, sym, .stay)
  | .unmark_w cnt sat' =>
    match sym with
    | .m0  => (.unmark_w cnt sat', .b0, .left)
    | .m1  => (.unmark_w cnt sat', .b1, .left)
    | .sep => (.back_c0 cnt sat', .sep, .left)
    | _    => (.reject, sym, .stay)
  | .back_c0 cnt sat' =>
    match sym with
    | .c0  => (.clause_tag ⟨cnt.val + 1, by omega⟩ sat', .b0, .right)
    | .b0  => (.back_c0 cnt sat', .b0, .left)
    | .b1  => (.back_c0 cnt sat', .b1, .left)
    | .sep => (.back_c0 cnt sat', .sep, .left)
    | _    => (.reject, sym, .stay)

/-- The 8-symbol `SymDTM` verifier for `ThreeSATLang`. -/
def satVerifier : SymDTM where
  numStates := vNumStates
  start := ⟨vToNat .p0, vToNat_lt .p0⟩
  accept := ⟨vToNat .accept, vToNat_lt .accept⟩
  reject := ⟨vToNat .reject, vToNat_lt .reject⟩
  accept_ne_reject := by decide
  transition := fun q sym =>
    let (q', w, d) := vTrans (vFromNat q.val) sym
    (⟨vToNat q', vToNat_lt q'⟩, w, d)

/-- Embed `VState` into `Fin satVerifier.numStates`. -/
def vToFin (s : VState) : Fin satVerifier.numStates :=
  ⟨vToNat s, vToNat_lt s⟩

theorem vToFin_inj {s₁ s₂ : VState} (h : vToFin s₁ = vToFin s₂) : s₁ = s₂ := by
  have hv := congrArg Fin.val h
  have h1 := vFromNat_vToNat s₁
  have h2 := vFromNat_vToNat s₂
  rw [← h1, ← h2]
  exact congrArg vFromNat hv

/-! ## Basic Step, Tape & Trailing-Blank Helpers -/

private theorem step_vState (s : VState) (hnh : s ≠ .accept ∧ s ≠ .reject) (t : SymTape) :
    symStep satVerifier { state := vToFin s, tape := t } =
      let (s', w, d) := vTrans s t.head
      { state := vToFin s', tape := symMoveTape t w d } := by
  have h1 : ¬ (vToFin s = satVerifier.accept ∨ vToFin s = satVerifier.reject) := by
    rintro (h | h)
    · exact hnh.1 (vToFin_inj h)
    · exact hnh.2 (vToFin_inj h)
  unfold symStep
  dsimp only
  split
  · exact absurd ‹_› h1
  · dsimp only [satVerifier, vToFin]
    rw [vFromNat_vToNat]

/-- Encode a bitstring as doubled `Sym.b0`/`Sym.b1` cells. -/
def doubleSyms : Bitstring → List Sym
  | [] => []
  | b :: bs => bitToSym b :: bitToSym b :: doubleSyms bs

/-- Mark a bit as `Sym.m0` / `Sym.m1`. -/
def bitToMark (b : Bool) : Sym :=
  if b then Sym.m1 else Sym.m0

private theorem bitToSym_false : bitToSym false = .b0 := rfl
private theorem bitToSym_true : bitToSym true = .b1 := rfl
private theorem bitToMark_false : bitToMark false = .m0 := rfl
private theorem bitToMark_true : bitToMark true = .m1 := rfl

private theorem doubleSyms_append (x y : Bitstring) :
    doubleSyms (x ++ y) = doubleSyms x ++ doubleSyms y := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [doubleSyms, ih]

private theorem doubleSyms_length (x : Bitstring) :
    (doubleSyms x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [doubleSyms, ih]; omega

private theorem doubleSyms_eq_flatMap (x : Bitstring) :
    doubleSyms x = (x.flatMap fun b => [b, b]).map bitToSym := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [doubleSyms, ih]

/-- Build a `SymTape` whose current head is the head of `r` (or `blank` if `r = []`). -/
def mkTape (l r : List Sym) : SymTape :=
  match r with
  | [] => { left := l, head := Sym.blank, right := [] }
  | h :: t => { left := l, head := h, right := t }

private theorem mkTape_cons (l : List Sym) (h : Sym) (t : List Sym) :
    mkTape l (h :: t) = { left := l, head := h, right := t } := rfl

private theorem symMoveTape_right_mkTape (l : List Sym) (h w : Sym) (t : List Sym) :
    symMoveTape { left := l, head := h, right := t } w .right = mkTape (w :: l) t := by
  cases t <;> rfl

/-- All symbols in `ts` are `Sym.blank` (captures trailing blanks accumulated on the right
when `mark_w` / `read_w` steps past the end of witness `w`). -/
def AllBlank (ts : List Sym) : Prop :=
  ∀ s ∈ ts, s = .blank

private theorem allBlank_nil : AllBlank [] := by
  intro _ h; cases h

private theorem allBlank_cons_blank {ts : List Sym} (hts : AllBlank ts) :
    AllBlank (.blank :: ts) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · rfl
  · exact hts x hmem

private theorem mkTape_allBlank_head (l ts : List Sym) (hts : AllBlank ts) :
    (mkTape l ts).head = .blank := by
  cases ts with
  | nil => rfl
  | cons s ss => exact hts s (by simp)

private theorem mkTape_allBlank_right (l ts : List Sym) (hts : AllBlank ts) :
    AllBlank (mkTape l ts).right := by
  cases ts with
  | nil => exact allBlank_nil
  | cons s ss =>
    intro x hx
    exact hts x (List.mem_cons_of_mem s hx)

/-! ## Pass 0 Correctness (`p0`..`p0_rewind`) -/

private theorem run_p0_scan (x : Bitstring) (l r : List Sym) :
    runSymDTM satVerifier (2 * x.length)
      { state := vToFin .p0, tape := mkTape l (doubleSyms x ++ r) } =
      { state := vToFin .p0, tape := mkTape ((doubleSyms x).reverse ++ l) r } := by
  induction x generalizing l with
  | nil => simp [doubleSyms, runSymDTM]
  | cons b bs ih =>
    have h2 : 2 * (b :: bs).length = 2 + 2 * bs.length := by simp; omega
    rw [h2, runSymDTM_add]
    have hstep :
        runSymDTM satVerifier 2
          { state := vToFin .p0, tape := mkTape l (doubleSyms (b :: bs) ++ r) } =
        { state := vToFin .p0
          tape := mkTape (bitToSym b :: bitToSym b :: l) (doubleSyms bs ++ r) } := by
      cases b <;> (
        simp only [runSymDTM, doubleSyms, bitToSym_false, bitToSym_true, List.cons_append, mkTape_cons]
        rw [step_vState .p0 (by decide)]
        simp only [vTrans, symMoveTape]
        rw [step_vState _ (by decide)]
        simp only [vTrans, symMoveTape_right_mkTape])
    rw [hstep, ih (bitToSym b :: bitToSym b :: l)]
    simp [doubleSyms, List.reverse_cons, List.append_assoc]

private theorem run_p0_rewind_nil (bs : List Bool) (r : List Sym) :
    runSymDTM satVerifier bs.length
      { state := vToFin .p0_rewind
        tape := match bs with
          | [] => { left := [], head := .blank, right := r }
          | b :: bs' => { left := bs'.map bitToSym, head := bitToSym b, right := r } } =
      { state := vToFin .p0_rewind
        tape := { left := [], head := .blank, right := bs.reverse.map bitToSym ++ r } } := by
  induction bs generalizing r with
  | nil => simp [runSymDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    cases bs with
    | nil =>
      cases b <;> (
        simp only [runSymDTM, List.map_nil, bitToSym_false, bitToSym_true]
        rw [step_vState .p0_rewind (by decide)]
        simp [vTrans, symMoveTape, runSymDTM, bitToSym_false, bitToSym_true])
    | cons b' bs' =>
      have h1 :
          runSymDTM satVerifier 1
            { state := vToFin .p0_rewind
              tape := { left := (b' :: bs').map bitToSym, head := bitToSym b, right := r } } =
          { state := vToFin .p0_rewind
            tape := { left := bs'.map bitToSym, head := bitToSym b', right := bitToSym b :: r } } := by
        cases b <;> (
          simp only [runSymDTM, List.map_cons, bitToSym_false, bitToSym_true]
          rw [step_vState .p0_rewind (by decide)]
          simp [vTrans, symMoveTape])
      rw [h1, ih (bitToSym b :: r)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem p0_mark_tape (bs : List Bool) (r : List Sym) :
    runSymDTM satVerifier 3
      { state := vToFin .p0
        tape := mkTape (bs.map bitToSym) (.b0 :: .b1 :: r) } =
    { state := vToFin .p0_rewind
      tape := match bs with
        | [] => { left := [], head := .blank, right := .sep :: .sep :: r }
        | b :: bs' => { left := bs'.map bitToSym, head := bitToSym b,
                        right := .sep :: .sep :: r } } := by
  simp only [runSymDTM, mkTape_cons]
  rw [step_vState .p0 (by decide)]; simp only [vTrans, symMoveTape]
  rw [step_vState .p0_saw0 (by decide)]; simp only [vTrans, symMoveTape]
  rw [step_vState .p0_markSep (by decide)]
  cases bs <;> simp [vTrans, symMoveTape]

/-- Pass 0 marks the `[b0, b1]` delimiter as `[sep, sep]` and positions the head at index `0`
in `4 * x.length + 4` steps. -/
theorem pass0_correct (x w : Bitstring) :
    runSymDTM satVerifier (4 * x.length + 4)
      (symInitConfig satVerifier (encodePair x w)) =
      { state := vToFin .cnf_tag
        tape := mkTape [.blank] (doubleSyms x ++ [.sep, .sep] ++ w.map bitToSym) } := by
  have hinit :
      symInitTape (encodePair x w) =
        mkTape [] (doubleSyms x ++ [.b0, .b1] ++ w.map bitToSym) := by
    unfold symInitTape encodePair
    have hmap : ((x.flatMap fun b => [b, b]) ++ [false, true] ++ w).map bitToSym =
        doubleSyms x ++ [.b0, .b1] ++ w.map bitToSym := by
      simp [List.map_append, doubleSyms_eq_flatMap, bitToSym_false, bitToSym_true]
    cases h : (x.flatMap fun b => [b, b]) ++ [false, true] ++ w with
    | nil =>
      have := congrArg List.length h
      simp at this
    | cons h0 t0 =>
      have hmap' : bitToSym h0 :: t0.map bitToSym = doubleSyms x ++ [.b0, .b1] ++ w.map bitToSym := by
        rw [← List.map_cons, ← h, hmap]
      simp only [mkTape]
      rw [← hmap']
  let bsRev : List Bool := (x.flatMap fun b => [b, b]).reverse
  have hbsLen : bsRev.length = 2 * x.length := by
    dsimp only [bsRev]
    have hlen : (x.flatMap fun b => [b, b]).length = 2 * x.length := by
      have := doubleSyms_length x
      rw [doubleSyms_eq_flatMap, List.length_map] at this
      exact this
    simp [hlen]
  have hrev_eq : (doubleSyms x).reverse = bsRev.map bitToSym := by
    dsimp only [bsRev]
    rw [doubleSyms_eq_flatMap, List.map_reverse]
  have hsplit : 4 * x.length + 4 = 2 * x.length + 3 + bsRev.length + 1 := by omega
  unfold symInitConfig
  change runSymDTM satVerifier (4 * x.length + 4)
    { state := vToFin .p0, tape := symInitTape (encodePair x w) } = _
  rw [hinit, hsplit, runSymDTM_add, runSymDTM_add, runSymDTM_add]
  have hscan := run_p0_scan x [] ([.b0, .b1] ++ w.map bitToSym)
  simp only [List.append_nil, List.append_assoc] at hscan ⊢
  rw [hscan, hrev_eq]
  simp only [List.cons_append, List.nil_append]
  rw [p0_mark_tape bsRev (w.map bitToSym), run_p0_rewind_nil]
  have hrev_back : bsRev.reverse.map bitToSym = doubleSyms x := by
    dsimp only [bsRev]
    rw [List.reverse_reverse, doubleSyms_eq_flatMap]
  rw [hrev_back]
  simp only [runSymDTM]
  rw [step_vState .p0_rewind (by decide)]
  simp only [vTrans, symMoveTape_right_mkTape, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Shuttle Movement Lemmas for `eval_nat` -/

private theorem run_go_sep_mark (cnt : Fin 3) (neg : Bool) (bs : List Bool) (l r : List Sym) :
    runSymDTM satVerifier bs.length
      { state := vToFin (.go_sep_mark cnt neg)
        tape := mkTape l (bs.map bitToSym ++ r) } =
      { state := vToFin (.go_sep_mark cnt neg)
        tape := mkTape (bs.reverse.map bitToSym ++ l) r } := by
  induction bs generalizing l with
  | nil => simp [runSymDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    have h1 :
        runSymDTM satVerifier 1
          { state := vToFin (.go_sep_mark cnt neg)
            tape := mkTape l (bitToSym b :: (bs.map bitToSym ++ r)) } =
        { state := vToFin (.go_sep_mark cnt neg)
          tape := mkTape (bitToSym b :: l) (bs.map bitToSym ++ r) } := by
      cases b <;> (
        simp only [runSymDTM, mkTape_cons, bitToSym_false, bitToSym_true]
        rw [step_vState (.go_sep_mark cnt neg) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape_right_mkTape])
    simp only [List.map_cons, List.cons_append]
    rw [h1, ih (bitToSym b :: l)]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem run_mark_w_skip (cnt : Fin 3) (neg : Bool) (w1 : Bitstring) (l r : List Sym) :
    runSymDTM satVerifier w1.length
      { state := vToFin (.mark_w cnt neg)
        tape := mkTape l (w1.map bitToMark ++ r) } =
      { state := vToFin (.mark_w cnt neg)
        tape := mkTape (w1.reverse.map bitToMark ++ l) r } := by
  induction w1 generalizing l with
  | nil => simp [runSymDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    have h1 :
        runSymDTM satVerifier 1
          { state := vToFin (.mark_w cnt neg)
            tape := mkTape l (bitToMark b :: (bs.map bitToMark ++ r)) } =
        { state := vToFin (.mark_w cnt neg)
          tape := mkTape (bitToMark b :: l) (bs.map bitToMark ++ r) } := by
      cases b <;> (
        simp only [runSymDTM, mkTape_cons, bitToMark_false, bitToMark_true]
        rw [step_vState (.mark_w cnt neg) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape_right_mkTape])
    simp only [List.map_cons, List.cons_append]
    rw [h1, ih (bitToMark b :: l)]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private def IsBackC1Sym : Sym → Prop
  | .b0 | .b1 | .sep | .m0 | .m1 => True
  | _ => False

private theorem isBackC1_bitToSym (b : Bool) : IsBackC1Sym (bitToSym b) := by
  cases b <;> trivial

private theorem isBackC1_bitToMark (b : Bool) : IsBackC1Sym (bitToMark b) := by
  cases b <;> trivial

private theorem run_back_c1 (cnt : Fin 3) (neg : Bool) (ss l r : List Sym)
    (hss : ∀ s ∈ ss, IsBackC1Sym s) :
    runSymDTM satVerifier ss.length
      { state := vToFin (.back_c1 cnt neg)
        tape := match ss with
          | [] => { left := l, head := .c1, right := r }
          | s :: ss' => { left := ss' ++ .c1 :: l, head := s, right := r } } =
      { state := vToFin (.back_c1 cnt neg)
        tape := { left := l, head := .c1, right := ss.reverse ++ r } } := by
  induction ss generalizing r with
  | nil => simp [runSymDTM]
  | cons s ss ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    have hs : IsBackC1Sym s := hss s (by simp)
    have hss' : ∀ x ∈ ss, IsBackC1Sym x := fun x hx => hss x (List.mem_cons_of_mem s hx)
    cases ss with
    | nil =>
      cases s <;> simp only [IsBackC1Sym] at hs
      all_goals (
        simp only [runSymDTM, List.nil_append]
        rw [step_vState (.back_c1 cnt neg) (by constructor <;> intro h <;> cases h)]
        simp [vTrans, symMoveTape, runSymDTM])
    | cons s' ss' =>
      have h1 :
          runSymDTM satVerifier 1
            { state := vToFin (.back_c1 cnt neg)
              tape := { left := (s' :: ss') ++ .c1 :: l, head := s, right := r } } =
          { state := vToFin (.back_c1 cnt neg)
            tape := { left := ss' ++ .c1 :: l, head := s', right := s :: r } } := by
        cases s <;> simp only [IsBackC1Sym] at hs
        all_goals (
          simp only [runSymDTM, List.cons_append]
          rw [step_vState (.back_c1 cnt neg) (by constructor <;> intro h <;> cases h)]
          simp [vTrans, symMoveTape])
      rw [h1, ih (s :: r) hss']
      simp [List.reverse_cons, List.append_assoc]

private theorem run_go_sep_read (cnt : Fin 3) (neg : Bool) (bs : List Bool) (l r : List Sym) :
    runSymDTM satVerifier bs.length
      { state := vToFin (.go_sep_read cnt neg)
        tape := mkTape l (bs.map bitToSym ++ r) } =
      { state := vToFin (.go_sep_read cnt neg)
        tape := mkTape (bs.reverse.map bitToSym ++ l) r } := by
  induction bs generalizing l with
  | nil => simp [runSymDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    have h1 :
        runSymDTM satVerifier 1
          { state := vToFin (.go_sep_read cnt neg)
            tape := mkTape l (bitToSym b :: (bs.map bitToSym ++ r)) } =
        { state := vToFin (.go_sep_read cnt neg)
          tape := mkTape (bitToSym b :: l) (bs.map bitToSym ++ r) } := by
      cases b <;> (
        simp only [runSymDTM, mkTape_cons, bitToSym_false, bitToSym_true]
        rw [step_vState (.go_sep_read cnt neg) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape_right_mkTape])
    simp only [List.map_cons, List.cons_append]
    rw [h1, ih (bitToSym b :: l)]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem run_read_w_skip (cnt : Fin 3) (neg : Bool) (w1 : Bitstring) (l r : List Sym) :
    runSymDTM satVerifier w1.length
      { state := vToFin (.read_w cnt neg)
        tape := mkTape l (w1.map bitToMark ++ r) } =
      { state := vToFin (.read_w cnt neg)
        tape := mkTape (w1.reverse.map bitToMark ++ l) r } := by
  induction w1 generalizing l with
  | nil => simp [runSymDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    have h1 :
        runSymDTM satVerifier 1
          { state := vToFin (.read_w cnt neg)
            tape := mkTape l (bitToMark b :: (bs.map bitToMark ++ r)) } =
        { state := vToFin (.read_w cnt neg)
          tape := mkTape (bitToMark b :: l) (bs.map bitToMark ++ r) } := by
      cases b <;> (
        simp only [runSymDTM, mkTape_cons, bitToMark_false, bitToMark_true]
        rw [step_vState (.read_w cnt neg) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape_right_mkTape])
    simp only [List.map_cons, List.cons_append]
    rw [h1, ih (bitToMark b :: l)]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem run_unmark_w (cnt : Fin 3) (sat' : Bool) (w1Rev : Bitstring) (l r : List Sym) :
    runSymDTM satVerifier w1Rev.length
      { state := vToFin (.unmark_w cnt sat')
        tape := match w1Rev with
          | [] => { left := l, head := .sep, right := r }
          | b :: bs' => { left := bs'.map bitToMark ++ .sep :: l, head := bitToMark b, right := r } } =
      { state := vToFin (.unmark_w cnt sat')
        tape := { left := l, head := .sep, right := w1Rev.reverse.map bitToSym ++ r } } := by
  induction w1Rev generalizing r with
  | nil => simp [runSymDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    cases bs with
    | nil =>
      cases b <;> (
        simp only [runSymDTM, List.map_nil, List.nil_append, bitToMark_false, bitToMark_true]
        rw [step_vState (.unmark_w cnt sat') (by constructor <;> intro h <;> cases h)]
        simp [vTrans, symMoveTape, runSymDTM, bitToSym_false, bitToSym_true])
    | cons b' bs' =>
      have h1 :
          runSymDTM satVerifier 1
            { state := vToFin (.unmark_w cnt sat')
              tape := { left := (b' :: bs').map bitToMark ++ .sep :: l,
                        head := bitToMark b, right := r } } =
          { state := vToFin (.unmark_w cnt sat')
            tape := { left := bs'.map bitToMark ++ .sep :: l,
                      head := bitToMark b', right := bitToSym b :: r } } := by
        cases b <;> (
          simp only [runSymDTM, List.map_cons, List.cons_append, bitToMark_false, bitToMark_true,
            bitToSym_false, bitToSym_true]
          rw [step_vState (.unmark_w cnt sat') (by constructor <;> intro h <;> cases h)]
          simp [vTrans, symMoveTape])
      rw [h1, ih (bitToSym b :: r)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

private def IsBackC0Sym : Sym → Prop
  | .b0 | .b1 | .sep => True
  | _ => False

private theorem isBackC0_bitToSym (b : Bool) : IsBackC0Sym (bitToSym b) := by
  cases b <;> trivial

private theorem run_back_c0 (cnt : Fin 3) (sat' : Bool) (ss l r : List Sym)
    (hss : ∀ s ∈ ss, IsBackC0Sym s) :
    runSymDTM satVerifier ss.length
      { state := vToFin (.back_c0 cnt sat')
        tape := match ss with
          | [] => { left := l, head := .c0, right := r }
          | s :: ss' => { left := ss' ++ .c0 :: l, head := s, right := r } } =
      { state := vToFin (.back_c0 cnt sat')
        tape := { left := l, head := .c0, right := ss.reverse ++ r } } := by
  induction ss generalizing r with
  | nil => simp [runSymDTM]
  | cons s ss ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runSymDTM_add]
    have hs : IsBackC0Sym s := hss s (by simp)
    have hss' : ∀ x ∈ ss, IsBackC0Sym x := fun x hx => hss x (List.mem_cons_of_mem s hx)
    cases ss with
    | nil =>
      cases s <;> simp only [IsBackC0Sym] at hs
      all_goals (
        simp only [runSymDTM, List.nil_append]
        rw [step_vState (.back_c0 cnt sat') (by constructor <;> intro h <;> cases h)]
        simp [vTrans, symMoveTape, runSymDTM])
    | cons s' ss' =>
      have h1 :
          runSymDTM satVerifier 1
            { state := vToFin (.back_c0 cnt sat')
              tape := { left := (s' :: ss') ++ .c0 :: l, head := s, right := r } } =
          { state := vToFin (.back_c0 cnt sat')
            tape := { left := ss' ++ .c0 :: l, head := s', right := s :: r } } := by
        cases s <;> simp only [IsBackC0Sym] at hs
        all_goals (
          simp only [runSymDTM, List.cons_append]
          rw [step_vState (.back_c0 cnt sat') (by constructor <;> intro h <;> cases h)]
          simp [vTrans, symMoveTape])
      rw [h1, ih (s :: r) hss']
      simp [List.reverse_cons, List.append_assoc]

/-! ## Single-Bit Shuttle Steps for `eval_nat` -/

/-- Advance the marked/unmarked split `(w1, w2)` of witness `w` by one bit. -/
private def markStep (w1 w2 : Bitstring) : Bitstring × Bitstring :=
  match w2 with
  | [] => (w1, [])
  | b :: w2' => (w1 ++ [b], w2')

private theorem markStep_append (w1 w2 : Bitstring) :
    (markStep w1 w2).1 ++ (markStep w1 w2).2 = w1 ++ w2 := by
  cases w2 with
  | nil => rfl
  | cons b w2' => simp [markStep]

private theorem markStep_getD (w1 w2 : Bitstring) (k : Nat) :
    (markStep w1 w2).2.getD k false = w2.getD (k + 1) false := by
  cases w2 with
  | nil => rfl
  | cons b w2' => rfl

/-- One full shuttle cycle of `eval_nat` on bit `true`: marks the next unmarked bit of `w`
(or hits `blank` past the end of `w`) and returns to `eval_nat` on `xs`. -/
private theorem run_eval_nat_one_bit (cnt : Fin 3) (neg : Bool)
    (xs w1 w2 : Bitstring) (l ts : List Sym) (hts : AllBlank ts) :
    ∃ ts', AllBlank ts' ∧
      runSymDTM satVerifier (4 * xs.length + 2 * w1.length + 8)
        { state := vToFin (.eval_nat cnt neg)
          tape := mkTape l (doubleSyms (true :: xs) ++ [.sep, .sep] ++
                            w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
      { state := vToFin (.eval_nat cnt neg)
        tape := mkTape (.b1 :: .b1 :: l)
                  (doubleSyms xs ++ [.sep, .sep] ++
                   (markStep w1 w2).1.map bitToMark ++ (markStep w1 w2).2.map bitToSym ++ ts') } := by
  let bs : List Bool := xs.flatMap fun b => [b, b]
  have hbs_len : bs.length = 2 * xs.length := by
    dsimp only [bs]
    have := doubleSyms_length xs
    rw [doubleSyms_eq_flatMap, List.length_map] at this
    exact this
  have hbs_eq : doubleSyms xs = bs.map bitToSym := doubleSyms_eq_flatMap xs
  let ss : List Sym := w1.reverse.map bitToMark ++ [.sep, .sep] ++ bs.reverse.map bitToSym
  have hss_len : ss.length = w1.length + 2 + 2 * xs.length := by
    simp [ss, hbs_len]; omega
  have hss_ok : ∀ s ∈ ss, IsBackC1Sym s := by
    intro s hs
    simp only [ss, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (⟨b, _, rfl⟩ | rfl | rfl) | ⟨b, _, rfl⟩
    · exact isBackC1_bitToMark b
    · trivial
    · trivial
    · exact isBackC1_bitToSym b
  have hss_rev : ss.reverse = bs.map bitToSym ++ [.sep, .sep] ++ w1.map bitToMark := by
    simp [ss, List.reverse_append, List.map_reverse, List.append_assoc]
  have hsplit : 4 * xs.length + 2 * w1.length + 8 =
      2 + bs.length + 2 + w1.length + 1 + ss.length + 1 := by omega
  have hreach_mark :
      runSymDTM satVerifier (2 + bs.length + 2 + w1.length)
        { state := vToFin (.eval_nat cnt neg)
          tape := mkTape l (doubleSyms (true :: xs) ++ [.sep, .sep] ++
                            w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
      { state := vToFin (.mark_w cnt neg)
        tape := mkTape (ss ++ .c1 :: .b1 :: l) (w2.map bitToSym ++ ts) } := by
    rw [runSymDTM_add, runSymDTM_add, runSymDTM_add]
    have s1 :
        runSymDTM satVerifier 2
          { state := vToFin (.eval_nat cnt neg)
            tape := mkTape l (doubleSyms (true :: xs) ++ [.sep, .sep] ++
                              w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
        { state := vToFin (.go_sep_mark cnt neg)
          tape := mkTape (.c1 :: .b1 :: l)
                    (bs.map bitToSym ++ (.sep :: .sep :: (w1.map bitToMark ++ (w2.map bitToSym ++ ts)))) } := by
      simp only [runSymDTM, doubleSyms, bitToSym_true, List.cons_append, List.append_assoc, mkTape_cons]
      rw [step_vState (.eval_nat cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape]
      rw [step_vState (.eval_nat_one cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape_right_mkTape, hbs_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [s1, run_go_sep_mark]
    have s2 :
        runSymDTM satVerifier 2
          { state := vToFin (.go_sep_mark cnt neg)
            tape := mkTape (bs.reverse.map bitToSym ++ .c1 :: .b1 :: l)
                      (.sep :: .sep :: (w1.map bitToMark ++ (w2.map bitToSym ++ ts))) } =
        { state := vToFin (.mark_w cnt neg)
          tape := mkTape (.sep :: .sep :: (bs.reverse.map bitToSym ++ .c1 :: .b1 :: l))
                    (w1.map bitToMark ++ (w2.map bitToSym ++ ts)) } := by
      simp only [runSymDTM, mkTape_cons]
      rw [step_vState (.go_sep_mark cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape]
      rw [step_vState (.skip_sep2_mark cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape_right_mkTape]
    rw [s2, run_mark_w_skip]
    simp only [ss, List.append_assoc, List.cons_append, List.nil_append]
  have hss_ne : ss ≠ [] := by
    simp [ss]
  obtain ⟨s0, ss0, hss_cons⟩ := List.exists_cons_of_ne_nil hss_ne
  cases w2 with
  | nil =>
    let ts' : List Sym := .blank :: (mkTape (ss ++ .c1 :: .b1 :: l) ts).right
    have hts' : AllBlank ts' := allBlank_cons_blank (mkTape_allBlank_right _ ts hts)
    refine ⟨ts', hts', ?_⟩
    rw [hsplit, runSymDTM_add, runSymDTM_add, runSymDTM_add, hreach_mark]
    have hstep_mark :
        runSymDTM satVerifier 1
          { state := vToFin (.mark_w cnt neg)
            tape := mkTape (ss ++ .c1 :: .b1 :: l) ([] ++ ts) } =
        { state := vToFin (.back_c1 cnt neg)
          tape := { left := ss0 ++ .c1 :: .b1 :: l, head := s0, right := ts' } } := by
      simp only [List.nil_append, runSymDTM]
      rw [step_vState (.mark_w cnt neg) (by constructor <;> intro h <;> cases h)]
      have hh : (mkTape (ss ++ .c1 :: .b1 :: l) ts).head = .blank :=
        mkTape_allBlank_head _ ts hts
      rw [hh]
      simp only [vTrans, symMoveTape]
      cases ts with
      | nil => simp [mkTape, hss_cons, ts']
      | cons t0 tr => simp [mkTape, hss_cons, ts']
    have hback := run_back_c1 cnt neg (s0 :: ss0) (.b1 :: l) ts' (by rwa [← hss_cons])
    dsimp only at hback
    simp only [List.map_nil]
    rw [hstep_mark, hss_cons, hback, ← hss_cons]
    simp only [runSymDTM]
    rw [step_vState (.back_c1 cnt neg) (by constructor <;> intro h <;> cases h)]
    simp only [vTrans, symMoveTape_right_mkTape, hss_rev, hbs_eq, markStep,
      List.map_nil, List.append_nil, List.append_assoc]
  | cons b w2' =>
    refine ⟨ts, hts, ?_⟩
    rw [hsplit, runSymDTM_add, runSymDTM_add, runSymDTM_add, hreach_mark]
    have hstep_mark :
        runSymDTM satVerifier 1
          { state := vToFin (.mark_w cnt neg)
            tape := mkTape (ss ++ .c1 :: .b1 :: l) ((b :: w2').map bitToSym ++ ts) } =
        { state := vToFin (.back_c1 cnt neg)
          tape := { left := ss0 ++ .c1 :: .b1 :: l, head := s0,
                    right := bitToMark b :: (w2'.map bitToSym ++ ts) } } := by
      cases b <;> (
        simp only [runSymDTM, List.map_cons, List.cons_append, mkTape_cons, bitToSym_false,
          bitToSym_true, bitToMark_false, bitToMark_true]
        rw [step_vState (.mark_w cnt neg) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape, hss_cons, List.cons_append])
    have hback := run_back_c1 cnt neg (s0 :: ss0) (.b1 :: l)
      (bitToMark b :: (w2'.map bitToSym ++ ts)) (by rwa [← hss_cons])
    dsimp only at hback
    rw [hstep_mark, hss_cons, hback, ← hss_cons]
    simp only [runSymDTM]
    rw [step_vState (.back_c1 cnt neg) (by constructor <;> intro h <;> cases h)]
    simp only [vTrans, symMoveTape_right_mkTape, hss_rev, hbs_eq, markStep,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- Final shuttle of `eval_nat` on bit `false`: reads `w2.getD 0 false`, unmarks all of `w1`,
restores the witness to `(w1 ++ w2).map bitToSym`, and transitions to `clause_tag (cnt+1) sat'`. -/
private theorem run_eval_nat_zero_bit (cnt : Fin 3) (neg : Bool)
    (xs w1 w2 : Bitstring) (l ts : List Sym) (hts : AllBlank ts) :
    ∃ ts', AllBlank ts' ∧
      runSymDTM satVerifier (4 * xs.length + 2 * w1.length + 8)
        { state := vToFin (.eval_nat cnt neg)
          tape := mkTape l (doubleSyms (false :: xs) ++ [.sep, .sep] ++
                            w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
      { state := vToFin (.clause_tag ⟨cnt.val + 1, by omega⟩
                          (if neg then !(w2.getD 0 false) else w2.getD 0 false))
        tape := mkTape (.b0 :: .b0 :: l)
                  (doubleSyms xs ++ [.sep, .sep] ++ (w1 ++ w2).map bitToSym ++ ts') } := by
  let bs : List Bool := xs.flatMap fun b => [b, b]
  have hbs_len : bs.length = 2 * xs.length := by
    dsimp only [bs]
    have := doubleSyms_length xs
    rw [doubleSyms_eq_flatMap, List.length_map] at this
    exact this
  have hbs_eq : doubleSyms xs = bs.map bitToSym := doubleSyms_eq_flatMap xs
  let ss0 : List Sym := .sep :: bs.reverse.map bitToSym
  have hss0_len : ss0.length = 1 + 2 * xs.length := by
    simp [ss0, hbs_len]; omega
  have hss0_ok : ∀ s ∈ ss0, IsBackC0Sym s := by
    intro s hs
    simp only [ss0, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨b, _, rfl⟩
    · trivial
    · exact isBackC0_bitToSym b
  have hss0_rev : ss0.reverse = bs.map bitToSym ++ [.sep] := by
    simp [ss0, List.reverse_cons, List.map_reverse]
  let sat' : Bool := if neg then !(w2.getD 0 false) else w2.getD 0 false
  have hreach_read :
      runSymDTM satVerifier (2 + bs.length + 2 + w1.length)
        { state := vToFin (.eval_nat cnt neg)
          tape := mkTape l (doubleSyms (false :: xs) ++ [.sep, .sep] ++
                            w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
      { state := vToFin (.read_w cnt neg)
        tape := mkTape (w1.reverse.map bitToMark ++ .sep :: (ss0 ++ .c0 :: .b0 :: l))
                  (w2.map bitToSym ++ ts) } := by
    rw [runSymDTM_add, runSymDTM_add, runSymDTM_add]
    have s1 :
        runSymDTM satVerifier 2
          { state := vToFin (.eval_nat cnt neg)
            tape := mkTape l (doubleSyms (false :: xs) ++ [.sep, .sep] ++
                              w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
        { state := vToFin (.go_sep_read cnt neg)
          tape := mkTape (.c0 :: .b0 :: l)
                    (bs.map bitToSym ++ (.sep :: .sep :: (w1.map bitToMark ++ (w2.map bitToSym ++ ts)))) } := by
      simp only [runSymDTM, doubleSyms, bitToSym_false, List.cons_append, List.append_assoc, mkTape_cons]
      rw [step_vState (.eval_nat cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape]
      rw [step_vState (.eval_nat_end cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape_right_mkTape, hbs_eq, List.append_assoc, List.cons_append, List.nil_append]
    rw [s1, run_go_sep_read]
    have s2 :
        runSymDTM satVerifier 2
          { state := vToFin (.go_sep_read cnt neg)
            tape := mkTape (bs.reverse.map bitToSym ++ .c0 :: .b0 :: l)
                      (.sep :: .sep :: (w1.map bitToMark ++ (w2.map bitToSym ++ ts))) } =
        { state := vToFin (.read_w cnt neg)
          tape := mkTape (.sep :: .sep :: (bs.reverse.map bitToSym ++ .c0 :: .b0 :: l))
                    (w1.map bitToMark ++ (w2.map bitToSym ++ ts)) } := by
      simp only [runSymDTM, mkTape_cons]
      rw [step_vState (.go_sep_read cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape]
      rw [step_vState (.skip_sep2_read cnt neg) (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape_right_mkTape]
    rw [s2, run_read_w_skip]
    simp only [ss0, List.cons_append]
  let mkUnmarkTape (r : List Sym) : SymTape :=
    match w1.reverse with
    | [] => { left := ss0 ++ .c0 :: .b0 :: l, head := .sep, right := r }
    | b :: bs' => { left := bs'.map bitToMark ++ .sep :: (ss0 ++ .c0 :: .b0 :: l),
                    head := bitToMark b, right := r }
  have hfinish :
      ∀ (ts' : List Sym),
        runSymDTM satVerifier (w1.reverse.length + 1 + ss0.length + 1)
          { state := vToFin (.unmark_w cnt sat')
            tape := mkUnmarkTape (w2.map bitToSym ++ ts') } =
        { state := vToFin (.clause_tag ⟨cnt.val + 1, by omega⟩ sat')
          tape := mkTape (.b0 :: .b0 :: l)
                    (doubleSyms xs ++ [.sep, .sep] ++ (w1 ++ w2).map bitToSym ++ ts') } := by
    intro ts'
    rw [runSymDTM_add, runSymDTM_add, runSymDTM_add]
    have hun := run_unmark_w cnt sat' w1.reverse (ss0 ++ .c0 :: .b0 :: l) (w2.map bitToSym ++ ts')
    have heq_un :
        runSymDTM satVerifier w1.reverse.length
          { state := vToFin (.unmark_w cnt sat')
            tape := mkUnmarkTape (w2.map bitToSym ++ ts') } =
        { state := vToFin (.unmark_w cnt sat')
          tape := { left := ss0 ++ .c0 :: .b0 :: l, head := .sep,
                    right := w1.reverse.reverse.map bitToSym ++ (w2.map bitToSym ++ ts') } } := by
      dsimp only [mkUnmarkTape]
      cases hrev : w1.reverse with
      | nil => rw [hrev] at hun; exact hun
      | cons b bs' => rw [hrev] at hun; exact hun
    rw [heq_un]
    have hs1 :
        runSymDTM satVerifier 1
          { state := vToFin (.unmark_w cnt sat')
            tape := { left := ss0 ++ .c0 :: .b0 :: l, head := .sep,
                      right := w1.reverse.reverse.map bitToSym ++ (w2.map bitToSym ++ ts') } } =
        { state := vToFin (.back_c0 cnt sat')
          tape := { left := bs.reverse.map bitToSym ++ .c0 :: .b0 :: l, head := .sep,
                    right := .sep :: (w1.map bitToSym ++ (w2.map bitToSym ++ ts')) } } := by
      simp only [runSymDTM, List.reverse_reverse, ss0, List.cons_append]
      rw [step_vState (.unmark_w cnt sat') (by constructor <;> intro h <;> cases h)]
      simp only [vTrans, symMoveTape]
    have hbc0 := run_back_c0 cnt sat' ss0 (.b0 :: l)
      (.sep :: (w1.map bitToSym ++ (w2.map bitToSym ++ ts'))) hss0_ok
    rw [hs1]
    rw [show runSymDTM satVerifier ss0.length
          { state := vToFin (.back_c0 cnt sat')
            tape := { left := bs.reverse.map bitToSym ++ .c0 :: .b0 :: l, head := .sep,
                      right := .sep :: (w1.map bitToSym ++ (w2.map bitToSym ++ ts')) } } =
        { state := vToFin (.back_c0 cnt sat')
          tape := { left := .b0 :: l, head := .c0,
                    right := ss0.reverse ++ .sep :: (w1.map bitToSym ++ (w2.map bitToSym ++ ts')) } }
        from hbc0]
    simp only [runSymDTM]
    rw [step_vState (.back_c0 cnt sat') (by constructor <;> intro h <;> cases h)]
    simp only [vTrans, symMoveTape_right_mkTape, hss0_rev, hbs_eq,
      List.map_append, List.append_assoc, List.cons_append, List.nil_append]
  have hrevlen : w1.reverse.length = w1.length := List.length_reverse
  have hassoc : 4 * xs.length + 2 * w1.length + 8 =
      ((2 + bs.length + 2 + w1.length) + 1) + (w1.reverse.length + 1 + ss0.length + 1) := by
    omega
  cases w2 with
  | nil =>
    let ts' : List Sym := .blank :: (mkTape (w1.reverse.map bitToMark ++ .sep :: (ss0 ++ .c0 :: .b0 :: l)) ts).right
    have hts' : AllBlank ts' := allBlank_cons_blank (mkTape_allBlank_right _ ts hts)
    refine ⟨ts', hts', ?_⟩
    have hsat'_eq : sat' = neg := by cases neg <;> rfl
    rw [hassoc,
        runSymDTM_add satVerifier ((2 + bs.length + 2 + w1.length) + 1),
        runSymDTM_add satVerifier (2 + bs.length + 2 + w1.length),
        hreach_read]
    have hread :
        runSymDTM satVerifier 1
          { state := vToFin (.read_w cnt neg)
            tape := mkTape (w1.reverse.map bitToMark ++ .sep :: (ss0 ++ .c0 :: .b0 :: l)) ([] ++ ts) } =
        { state := vToFin (.unmark_w cnt sat')
          tape := mkUnmarkTape ([] ++ ts') } := by
      dsimp only [mkUnmarkTape]
      simp only [List.nil_append, runSymDTM]
      rw [step_vState (.read_w cnt neg) (by constructor <;> intro h <;> cases h)]
      have hh := mkTape_allBlank_head (w1.reverse.map bitToMark ++ .sep :: (ss0 ++ .c0 :: .b0 :: l)) ts hts
      rw [hh]
      simp only [vTrans, hsat'_eq]
      cases ts with
      | nil => cases w1.reverse <;> simp [mkTape, symMoveTape, ts']
      | cons t0 tr => cases w1.reverse <;> simp [mkTape, symMoveTape, ts']
    simp only [List.map_nil]
    rw [hread]
    simpa [sat'] using hfinish ts'
  | cons b w2' =>
    refine ⟨ts, hts, ?_⟩
    rw [hassoc,
        runSymDTM_add satVerifier ((2 + bs.length + 2 + w1.length) + 1),
        runSymDTM_add satVerifier (2 + bs.length + 2 + w1.length),
        hreach_read]
    have hread :
        runSymDTM satVerifier 1
          { state := vToFin (.read_w cnt neg)
            tape := mkTape (w1.reverse.map bitToMark ++ .sep :: (ss0 ++ .c0 :: .b0 :: l))
                      ((b :: w2').map bitToSym ++ ts) } =
        { state := vToFin (.unmark_w cnt sat')
          tape := mkUnmarkTape ((b :: w2').map bitToSym ++ ts) } := by
      dsimp only [mkUnmarkTape]
      cases b <;> cases neg <;> (
        simp only [runSymDTM, List.map_cons, List.cons_append, mkTape_cons, bitToSym_false,
          bitToSym_true, sat', List.getD]
        rw [step_vState (.read_w cnt _) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans]
        cases w1.reverse <;> simp [symMoveTape])
    rw [hread]
    exact hfinish ts

/-! ## Prefix-Free Encoding Helpers & Variable Bounds -/

private theorem encodeNat_prefix_free {v₁ v₂ : Nat} {r₁ r₂ : Bitstring}
    (h : encodeNat v₁ ++ r₁ = encodeNat v₂ ++ r₂) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  have h1 := decodeNat_encodeNat v₁ r₁
  have h2 := decodeNat_encodeNat v₂ r₂
  rw [h] at h1
  rw [h1] at h2
  have hinj := Option.some.inj h2
  exact ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj hinj).2⟩

private theorem encodeClause_prefix_free {c₁ c₂ : Clause} {r₁ r₂ : Bitstring}
    (h : encodeClause c₁ ++ r₁ = encodeClause c₂ ++ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  let k := max c₁.length c₂.length + 1
  have h1 := decodeClause_encodeClause c₁ k r₁ (by omega)
  have h2 := decodeClause_encodeClause c₂ k r₂ (by omega)
  rw [h] at h1
  rw [h1] at h2
  have hinj := Option.some.inj h2
  exact ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj hinj).2⟩

private theorem encodeNat_length (v : Nat) : (encodeNat v).length = v + 1 := by
  simp [encodeNat]

private theorem clauseMaxVar_le_encodeClause_length (c : Clause) :
    clauseMaxVar c ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [clauseMaxVar, encodeClause, encodeList]
  | cons l ls ih =>
    simp only [clauseMaxVar, encodeClause, encodeList, encodeLit, List.length_cons,
      List.length_append, encodeNat_length] at ih ⊢
    omega

/-- Every variable index in `φ` is bounded by `(encodeCNF φ).length`. -/
theorem cnfMaxVar_le_encodeCNF_length (φ : CNF) :
    cnfMaxVar φ ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [cnfMaxVar, encodeCNF, encodeList]
  | cons c cs ih =>
    have hc := clauseMaxVar_le_encodeClause_length c
    simp only [cnfMaxVar, encodeCNF, encodeList, List.length_cons, List.length_append] at ih ⊢
    omega

/-! ## Unified Halting & Exactness Theorems for Pass 1 -/

/-- Uniform per-bit step budget for Pass 1. -/
private def stepBudget (nX nW : Nat) : Nat :=
  4 * nX + 2 * nW + 12

private theorem stepBudget_mono {a b nW : Nat} (h : a ≤ b) :
    stepBudget a nW ≤ stepBudget b nW := by
  unfold stepBudget; omega

private theorem le_stepBudget_mul (c a b nW : Nat) (hc : c ≤ 12) (hb : 1 ≤ b) :
    c ≤ stepBudget a nW * b := by
  have h1 : 12 ≤ stepBudget a nW := by unfold stepBudget; omega
  have h2 : stepBudget a nW * 1 ≤ stepBudget a nW * b := Nat.mul_le_mul_left _ hb
  omega

/-- `skip_nat` either rejects on a prefix without `false`, or consumes `encodeNat v`
and advances to `clause_tag (cnt + 1) true`. -/
private theorem run_skip_nat (cnt : Fin 3) (xs w : Bitstring) (l ts : List Sym) :
    ∃ (k : Nat) (res : Option (Nat × Bitstring)),
      match res with
      | none =>
        k ≤ stepBudget xs.length w.length * (xs.length + 1) ∧
        (runSymDTM satVerifier k
          { state := vToFin (.skip_nat cnt)
            tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++ w.map bitToSym ++ ts) }).state =
          vToFin .reject ∧
        ∀ v rest, xs ≠ encodeNat v ++ rest
      | some (v, rest) =>
        xs = encodeNat v ++ rest ∧
        k ≤ stepBudget xs.length w.length * (encodeNat v).length ∧
        runSymDTM satVerifier k
          { state := vToFin (.skip_nat cnt)
            tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } =
        { state := vToFin (.clause_tag ⟨cnt.val + 1, by omega⟩ true)
          tape := mkTape ((doubleSyms (encodeNat v)).reverse ++ l)
                    (doubleSyms rest ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } := by
  induction xs generalizing l with
  | nil =>
    refine ⟨1, none, ?_, ?_, ?_⟩
    · exact le_stepBudget_mul 1 _ _ _ (by omega) (by omega)
    · simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
      rw [step_vState (.skip_nat cnt) (by constructor <;> intro h <;> cases h)]
      rfl
    · intro v rest h
      have := congrArg List.length h
      simp [encodeNat] at this
  | cons b xs' ih =>
    cases b with
    | false =>
      refine ⟨2, some (0, xs'), rfl, ?_, ?_⟩
      · exact le_stepBudget_mul 2 _ _ _ (by omega) (by simp [encodeNat])
      · simp only [runSymDTM, doubleSyms, bitToSym_false, encodeNat, List.replicate_zero,
          List.nil_append, List.cons_append, List.append_assoc, List.reverse_cons,
          List.reverse_nil, mkTape_cons]
        rw [step_vState (.skip_nat cnt) (by constructor <;> intro h <;> cases h)]; simp only [vTrans, symMoveTape]
        rw [step_vState (.skip_nat_end cnt) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape_right_mkTape, List.append_assoc, List.cons_append, List.nil_append]
    | true =>
      have h2 :
          runSymDTM satVerifier 2
            { state := vToFin (.skip_nat cnt)
              tape := mkTape l (doubleSyms (true :: xs') ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } =
          { state := vToFin (.skip_nat cnt)
            tape := mkTape (.b1 :: .b1 :: l)
                      (doubleSyms xs' ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } := by
        simp only [runSymDTM, doubleSyms, bitToSym_true, List.cons_append, List.append_assoc, mkTape_cons]
        rw [step_vState (.skip_nat cnt) (by constructor <;> intro h <;> cases h)]; simp only [vTrans, symMoveTape]
        rw [step_vState (.skip_nat_one cnt) (by constructor <;> intro h <;> cases h)]
        simp only [vTrans, symMoveTape_right_mkTape, List.append_assoc, List.cons_append, List.nil_append]
      rcases ih (.b1 :: .b1 :: l) with ⟨k, res, hres⟩
      cases res with
      | none =>
        rcases hres with ⟨hk, hrej, hno⟩
        refine ⟨2 + k, none, ?_, ?_, ?_⟩
        · have hB := stepBudget_mono (nW := w.length) (show xs'.length ≤ (true :: xs').length by simp)
          have hmul : stepBudget xs'.length w.length * (xs'.length + 1) ≤
              stepBudget (true :: xs').length w.length * (xs'.length + 1) :=
            Nat.mul_le_mul_right _ hB
          have h12 : 2 ≤ stepBudget (true :: xs').length w.length := by unfold stepBudget; omega
          simp only [List.length_cons] at hmul h12 ⊢
          rw [Nat.mul_succ]
          omega
        · rw [runSymDTM_add, h2]; exact hrej
        · intro v rest h
          cases v with
          | zero => simp [encodeNat] at h
          | succ v' =>
            simp only [encodeNat, List.replicate_succ, List.cons_append, List.cons.injEq] at h
            exact hno v' rest h.2
      | some vr =>
        rcases vr with ⟨v, rest⟩
        rcases hres with ⟨hxs', hk, hrun⟩
        refine ⟨2 + k, some (v + 1, rest), ?_, ?_, ?_⟩
        · simp [encodeNat, List.replicate_succ, hxs']
        · have hB := stepBudget_mono (nW := w.length) (show xs'.length ≤ (true :: xs').length by simp)
          have hmul : stepBudget xs'.length w.length * (encodeNat v).length ≤
              stepBudget (true :: xs').length w.length * (encodeNat v).length :=
            Nat.mul_le_mul_right _ hB
          have h12 : 2 ≤ stepBudget (true :: xs').length w.length := by unfold stepBudget; omega
          have hlen : (encodeNat (v + 1)).length = (encodeNat v).length + 1 := by simp [encodeNat]
          rw [hlen, Nat.mul_succ]
          omega
        · rw [runSymDTM_add, h2, hrun]
          have hds : doubleSyms (encodeNat (v + 1)) = .b1 :: .b1 :: doubleSyms (encodeNat v) := by
            simp [encodeNat, List.replicate_succ, doubleSyms, bitToSym_true]
          rw [hds]
          simp [List.reverse_cons, List.append_assoc]

/-- `eval_nat` either rejects on a prefix without `false`, or consumes `encodeNat v`,
evaluates literal `⟨v, neg⟩` against `w2`, restores all witness marks, and advances to
`clause_tag (cnt + 1) sat'`. -/
private theorem run_eval_nat (cnt : Fin 3) (neg : Bool) (xs w1 w2 : Bitstring)
    (l ts : List Sym) (hts : AllBlank ts) :
    ∃ (k : Nat) (res : Option (Nat × Bitstring × List Sym)),
      match res with
      | none =>
        k ≤ stepBudget xs.length (w1 ++ w2).length * (xs.length + 1) ∧
        (runSymDTM satVerifier k
          { state := vToFin (.eval_nat cnt neg)
            tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++
                              w1.map bitToMark ++ w2.map bitToSym ++ ts) }).state =
          vToFin .reject ∧
        ∀ v rest, xs ≠ encodeNat v ++ rest
      | some (v, rest, ts') =>
        xs = encodeNat v ++ rest ∧
        AllBlank ts' ∧
        k ≤ stepBudget xs.length (w1 ++ w2).length * (encodeNat v).length ∧
        runSymDTM satVerifier k
          { state := vToFin (.eval_nat cnt neg)
            tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++
                              w1.map bitToMark ++ w2.map bitToSym ++ ts) } =
        { state := vToFin (.clause_tag ⟨cnt.val + 1, by omega⟩
                            (if neg then !(w2.getD v false) else w2.getD v false))
          tape := mkTape ((doubleSyms (encodeNat v)).reverse ++ l)
                    (doubleSyms rest ++ [.sep, .sep] ++ (w1 ++ w2).map bitToSym ++ ts') } := by
  induction xs generalizing w1 w2 l ts with
  | nil =>
    refine ⟨1, none, ?_, ?_, ?_⟩
    · exact le_stepBudget_mul 1 _ _ _ (by omega) (by omega)
    · simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
      rw [step_vState (.eval_nat cnt neg) (by constructor <;> intro h <;> cases h)]
      rfl
    · intro v rest h
      have := congrArg List.length h
      simp [encodeNat] at this
  | cons b xs' ih =>
    cases b with
    | false =>
      rcases run_eval_nat_zero_bit cnt neg xs' w1 w2 l ts hts with ⟨ts', hts', hrun⟩
      refine ⟨4 * xs'.length + 2 * w1.length + 8, some (0, xs', ts'), rfl, hts', ?_, ?_⟩
      · unfold stepBudget
        simp only [encodeNat, List.replicate_zero, List.nil_append, List.length_cons,
          List.length_nil, List.length_append]
        omega
      · simpa [encodeNat, doubleSyms, bitToSym_false, List.reverse_cons, List.append_assoc] using hrun
    | true =>
      rcases run_eval_nat_one_bit cnt neg xs' w1 w2 l ts hts with ⟨ts₁, hts₁, hstep⟩
      let w1' := (markStep w1 w2).1
      let w2' := (markStep w1 w2).2
      have hw_eq : w1' ++ w2' = w1 ++ w2 := markStep_append w1 w2
      rcases ih w1' w2' (.b1 :: .b1 :: l) ts₁ hts₁ with ⟨k, res, hres⟩
      have h1_le : 4 * xs'.length + 2 * w1.length + 8 ≤ stepBudget (true :: xs').length (w1 ++ w2).length := by
        unfold stepBudget
        simp only [List.length_cons, List.length_append]
        omega
      have hB : stepBudget xs'.length (w1' ++ w2').length ≤ stepBudget (true :: xs').length (w1 ++ w2).length := by
        rw [hw_eq]
        exact stepBudget_mono (by simp)
      cases res with
      | none =>
        rcases hres with ⟨hk, hrej, hno⟩
        refine ⟨(4 * xs'.length + 2 * w1.length + 8) + k, none, ?_, ?_, ?_⟩
        · have hmul : stepBudget xs'.length (w1' ++ w2').length * (xs'.length + 1) ≤
              stepBudget (true :: xs').length (w1 ++ w2).length * (xs'.length + 1) :=
            Nat.mul_le_mul_right _ hB
          simp only [List.length_cons] at h1_le hmul ⊢
          rw [Nat.mul_succ]
          omega
        · rw [runSymDTM_add, hstep]; exact hrej
        · intro v rest h
          cases v with
          | zero => simp [encodeNat] at h
          | succ v' =>
            simp only [encodeNat, List.replicate_succ, List.cons_append, List.cons.injEq] at h
            exact hno v' rest h.2
      | some vrt =>
        rcases vrt with ⟨v, rest, ts₂⟩
        rcases hres with ⟨hxs', hts₂, hk, hrun⟩
        refine ⟨(4 * xs'.length + 2 * w1.length + 8) + k, some (v + 1, rest, ts₂), ?_, hts₂, ?_, ?_⟩
        · simp [encodeNat, List.replicate_succ, hxs']
        · have hmul : stepBudget xs'.length (w1' ++ w2').length * (encodeNat v).length ≤
              stepBudget (true :: xs').length (w1 ++ w2).length * (encodeNat v).length :=
            Nat.mul_le_mul_right _ hB
          have hlen : (encodeNat (v + 1)).length = (encodeNat v).length + 1 := by simp [encodeNat]
          rw [hlen, Nat.mul_succ]
          omega
        · rw [runSymDTM_add, hstep, hrun]
          have hds : doubleSyms (encodeNat (v + 1)) = .b1 :: .b1 :: doubleSyms (encodeNat v) := by
            simp [encodeNat, List.replicate_succ, doubleSyms, bitToSym_true]
          have hget : w2'.getD v false = w2.getD (v + 1) false := markStep_getD w1 w2 v
          rw [hds, hw_eq, hget]
          simp [List.reverse_cons, List.append_assoc]

/-- Unified halting and exactness theorem for `clause_tag cnt sat` over any `xs : Bitstring`. -/
private theorem run_clause_tag (n : Nat) :
    ∀ (xs : Bitstring), xs.length ≤ n →
    ∀ (cnt : Fin 4) (sat : Bool) (w : Bitstring) (l ts : List Sym), AllBlank ts →
      ∃ (k : Nat) (res : Option (Clause × Bitstring × List Sym)),
        match res with
        | none =>
          k ≤ stepBudget xs.length w.length * (xs.length + 1) ∧
          (runSymDTM satVerifier k
            { state := vToFin (.clause_tag cnt sat)
              tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++ w.map bitToSym ++ ts) }).state =
            vToFin .reject ∧
          ∀ c rest, xs = encodeClause c ++ rest → cnt.val + c.length ≤ 3 →
            (sat || evalClause c (bitstringToAssignment w)) = false
        | some (c, rest, ts') =>
          xs = encodeClause c ++ rest ∧
          cnt.val + c.length ≤ 3 ∧
          (sat || evalClause c (bitstringToAssignment w)) = true ∧
          AllBlank ts' ∧
          k ≤ stepBudget xs.length w.length * (encodeClause c).length ∧
          runSymDTM satVerifier k
            { state := vToFin (.clause_tag cnt sat)
              tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } =
          { state := vToFin .cnf_tag
            tape := mkTape ((doubleSyms (encodeClause c)).reverse ++ l)
                      (doubleSyms rest ++ [.sep, .sep] ++ w.map bitToSym ++ ts') } := by
  induction n with
  | zero =>
    intro xs hxs cnt sat w l ts hts
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨1, none, ?_, ?_, ?_⟩
    · exact le_stepBudget_mul 1 _ _ _ (by omega) (by omega)
    · simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
      rw [step_vState (.clause_tag cnt sat) (by constructor <;> intro h <;> cases h)]
      rfl
    · intro c rest h _
      have := congrArg List.length h
      have hgt := length_encodeList_ge encodeLit c
      simp only [encodeClause, List.length_nil, List.length_append] at this
      omega
  | succ n ih =>
    intro xs hxs cnt sat w l ts hts
    cases xs with
    | nil =>
      refine ⟨1, none, ?_, ?_, ?_⟩
      · exact le_stepBudget_mul 1 _ _ _ (by omega) (by omega)
      · simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
        rw [step_vState (.clause_tag cnt sat) (by constructor <;> intro h <;> cases h)]
        rfl
      · intro c rest h _
        have := congrArg List.length h
        have hgt := length_encodeList_ge encodeLit c
        simp only [encodeClause, List.length_nil, List.length_append] at this
        omega
    | cons b xs' =>
      cases b with
      | false =>
        cases sat with
        | true =>
          refine ⟨2, some ([], xs', ts), rfl, ?_, rfl, hts, ?_, ?_⟩
          · have := cnt.isLt; simp; omega
          · exact le_stepBudget_mul 2 _ _ _ (by omega) (by simp [encodeClause, encodeList])
          · simp only [runSymDTM, doubleSyms, bitToSym_false, encodeClause, encodeList,
              List.cons_append, List.append_assoc, List.reverse_cons, List.reverse_nil,
              List.nil_append, mkTape_cons]
            rw [step_vState (.clause_tag cnt true) (by constructor <;> intro h <;> cases h)]
            simp only [vTrans, symMoveTape]
            rw [step_vState (.clause_end_2 true) (by constructor <;> intro h <;> cases h)]
            simp only [vTrans, ↓reduceIte, symMoveTape_right_mkTape, List.append_assoc,
              List.cons_append, List.nil_append]
        | false =>
          refine ⟨2, none, ?_, ?_, ?_⟩
          · exact le_stepBudget_mul 2 _ _ _ (by omega) (by simp)
          · simp only [runSymDTM, doubleSyms, bitToSym_false, List.cons_append, List.append_assoc, mkTape_cons]
            rw [step_vState (.clause_tag cnt false) (by constructor <;> intro h <;> cases h)]
            simp only [vTrans, symMoveTape]
            rw [step_vState (.clause_end_2 false) (by constructor <;> intro h <;> cases h)]
            rfl
          · intro c rest h _
            cases c with
            | nil => rfl
            | cons l0 ls0 => simp [encodeClause, encodeList] at h
      | true =>
        by_cases hcnt : cnt.val < 3
        · have h2_lit :
              runSymDTM satVerifier 2
                { state := vToFin (.clause_tag cnt sat)
                  tape := mkTape l (doubleSyms (true :: xs') ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } =
              { state := vToFin (.lit_pol ⟨cnt.val, hcnt⟩ sat)
                tape := mkTape (.b1 :: .b1 :: l)
                          (doubleSyms xs' ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } := by
            simp only [runSymDTM, doubleSyms, bitToSym_true, List.cons_append, List.append_assoc, mkTape_cons]
            rw [step_vState (.clause_tag cnt sat) (by constructor <;> intro h <;> cases h)]
            simp only [vTrans, hcnt, ↓reduceDIte, symMoveTape]
            rw [step_vState (.clause_lit_2 ⟨cnt.val, hcnt⟩ sat) (by constructor <;> intro h <;> cases h)]
            simp only [vTrans, symMoveTape_right_mkTape, List.append_assoc, List.cons_append, List.nil_append]
          cases xs' with
          | nil =>
            refine ⟨3, none, ?_, ?_, ?_⟩
            · exact le_stepBudget_mul 3 _ _ _ (by omega) (by simp)
            · rw [show (3 : Nat) = 2 + 1 by decide, runSymDTM_add, h2_lit]
              simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
              rw [step_vState (.lit_pol ⟨cnt.val, hcnt⟩ sat) (by constructor <;> intro h <;> cases h)]
              rfl
            · intro c rest h _
              cases c with
              | nil => simp [encodeClause, encodeList] at h
              | cons l0 ls0 =>
                simp only [encodeClause, encodeList, encodeLit, List.cons_append, List.cons.injEq] at h
                have := congrArg List.length h.2
                simp at this
          | cons neg xs'' =>
            let cnt3 : Fin 3 := ⟨cnt.val, hcnt⟩
            have hpol :
                runSymDTM satVerifier 4
                  { state := vToFin (.clause_tag cnt sat)
                    tape := mkTape l (doubleSyms (true :: neg :: xs'') ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } =
                { state := vToFin (if sat then .skip_nat cnt3 else .eval_nat cnt3 neg)
                  tape := mkTape (bitToSym neg :: bitToSym neg :: .b1 :: .b1 :: l)
                            (doubleSyms xs'' ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } := by
              rw [show (4 : Nat) = 2 + 2 by decide, runSymDTM_add, h2_lit]
              cases neg <;> cases sat <;> (
                simp only [runSymDTM, doubleSyms, bitToSym_false, bitToSym_true, List.cons_append,
                  List.append_assoc, mkTape_cons]
                rw [step_vState (.lit_pol cnt3 _) (by constructor <;> intro h <;> cases h)]
                simp only [vTrans, symMoveTape]
                rw [step_vState (.lit_pol_2 cnt3 _ _) (by constructor <;> intro h <;> cases h)]
                simp [vTrans, symMoveTape_right_mkTape, List.append_assoc])
            let B := stepBudget (true :: neg :: xs'').length w.length
            have hB_ge : 12 ≤ B := by dsimp only [B]; unfold stepBudget; omega
            have hB_xs'' : stepBudget xs''.length w.length ≤ B :=
              stepBudget_mono (by simp; omega)
            cases sat with
            | true =>
              rcases run_skip_nat cnt3 xs'' w (bitToSym neg :: bitToSym neg :: .b1 :: .b1 :: l) ts
                with ⟨k₁, res₁, hres₁⟩
              cases res₁ with
              | none =>
                rcases hres₁ with ⟨hk₁, hrej₁, hno₁⟩
                refine ⟨4 + k₁, none, ?_, ?_, ?_⟩
                · have hmul : stepBudget xs''.length w.length * (xs''.length + 1) ≤ B * (xs''.length + 1) :=
                    Nat.mul_le_mul_right _ hB_xs''
                  have hmul2 : B * (xs''.length + 1) + B ≤ B * (xs''.length + 3) := by
                    have : B * (xs''.length + 3) = B * (xs''.length + 1) + B * 2 := by
                      rw [← Nat.mul_add]
                    omega
                  dsimp only [B] at hmul hmul2 hB_ge
                  simp only [List.length_cons] at hmul hmul2 hB_ge ⊢
                  have h3 : xs''.length + 3 = xs''.length + 1 + 1 + 1 := by omega
                  rw [h3] at hmul2
                  omega
                · rw [runSymDTM_add, hpol]; simp only [↓reduceIte]; exact hrej₁
                · intro c rest h _
                  cases c with
                  | nil => simp [encodeClause, encodeList] at h
                  | cons l0 ls0 =>
                    simp only [encodeClause, encodeList, encodeLit, List.cons_append,
                      List.append_assoc, List.cons.injEq] at h
                    exact absurd h.2.2 (hno₁ l0.var (encodeClause ls0 ++ rest))
              | some vr =>
                rcases vr with ⟨v, rest₁⟩
                rcases hres₁ with ⟨hxs'', hk₁, hrun₁⟩
                have hrest₁_len : rest₁.length ≤ n := by
                  have := congrArg List.length hxs''
                  simp only [List.length_append, encodeNat_length] at this
                  simp only [List.length_cons] at hxs
                  omega
                have hB_rest₁ : stepBudget rest₁.length w.length ≤ B :=
                  stepBudget_mono (by
                    have := congrArg List.length hxs''
                    simp only [List.length_append, List.length_cons] at this ⊢
                    omega)
                rcases ih rest₁ hrest₁_len ⟨cnt3.val + 1, by omega⟩ true w
                    ((doubleSyms (encodeNat v)).reverse ++ bitToSym neg :: bitToSym neg :: .b1 :: .b1 :: l)
                    ts hts with ⟨k₂, res₂, hres₂⟩
                cases res₂ with
                | none =>
                  rcases hres₂ with ⟨hk₂, hrej₂, hno₂⟩
                  refine ⟨4 + k₁ + k₂, none, ?_, ?_, ?_⟩
                  · have hm1 : stepBudget xs''.length w.length * (encodeNat v).length ≤ B * (encodeNat v).length :=
                      Nat.mul_le_mul_right _ hB_xs''
                    have hm2 : stepBudget rest₁.length w.length * (rest₁.length + 1) ≤ B * (rest₁.length + 1) :=
                      Nat.mul_le_mul_right _ hB_rest₁
                    have hlen_tot : (true :: neg :: xs'').length = 2 + (encodeNat v).length + rest₁.length := by
                      rw [hxs'']; simp; omega
                    have hsum : B + B * (encodeNat v).length + B * (rest₁.length + 1) =
                        B * (2 + (encodeNat v).length + rest₁.length) := by
                      have : 1 + (encodeNat v).length + (rest₁.length + 1) = 2 + (encodeNat v).length + rest₁.length := by omega
                      calc B + B * (encodeNat v).length + B * (rest₁.length + 1)
                          = B * 1 + B * (encodeNat v).length + B * (rest₁.length + 1) := by simp
                        _ = B * (1 + (encodeNat v).length + (rest₁.length + 1)) := by
                              rw [← Nat.mul_add, ← Nat.mul_add]
                        _ = B * (2 + (encodeNat v).length + rest₁.length) := by rw [this]
                    have hle_succ : B * (true :: neg :: xs'').length ≤ B * ((true :: neg :: xs'').length + 1) :=
                      Nat.mul_le_mul_left B (Nat.le_succ _)
                    rw [← hlen_tot] at hsum
                    dsimp only [B] at hm1 hm2 hB_ge hsum hle_succ
                    omega
                  · rw [runSymDTM_add, runSymDTM_add, hpol]; simp only [↓reduceIte]; rw [hrun₁]; exact hrej₂
                  · intro c rest h hclen
                    cases c with
                    | nil => simp [encodeClause, encodeList] at h
                    | cons l0 ls0 =>
                      simp only [encodeClause, encodeList, encodeLit, List.cons_append,
                        List.append_assoc, List.cons.injEq] at h
                      have hpf := encodeNat_prefix_free (hxs''.symm.trans h.2.2)
                      have hfalse := hno₂ ls0 rest hpf.2 (by simp [cnt3] at hclen ⊢; omega)
                      simp at hfalse
                | some crt =>
                  rcases crt with ⟨ls, rest₂, ts₂⟩
                  rcases hres₂ with ⟨hrest₁_eq, hls_len, _, hts₂, hk₂, hrun₂⟩
                  let lit : Literal := Literal.mk v neg
                  refine ⟨4 + k₁ + k₂, some (lit :: ls, rest₂, ts₂), ?_, ?_, rfl, hts₂, ?_, ?_⟩
                  · simp [encodeClause, encodeList, encodeLit, lit, hxs'', hrest₁_eq, List.append_assoc]
                  · simp [cnt3] at hls_len ⊢; omega
                  · have hm1 : stepBudget xs''.length w.length * (encodeNat v).length ≤ B * (encodeNat v).length :=
                      Nat.mul_le_mul_right _ hB_xs''
                    have hm2 : stepBudget rest₁.length w.length * (encodeClause ls).length ≤ B * (encodeClause ls).length :=
                      Nat.mul_le_mul_right _ hB_rest₁
                    have hcl : (encodeClause (lit :: ls)).length = 2 + (encodeNat v).length + (encodeClause ls).length := by
                      simp [encodeClause, encodeList, encodeLit, lit]; omega
                    have hsum : B * 2 + B * (encodeNat v).length + B * (encodeClause ls).length =
                        B * (2 + (encodeNat v).length + (encodeClause ls).length) := by
                      rw [← Nat.mul_add, ← Nat.mul_add]
                    rw [hcl]
                    dsimp only [B] at hm1 hm2 hB_ge hsum
                    omega
                  · rw [runSymDTM_add, runSymDTM_add, hpol]; simp only [↓reduceIte]; rw [hrun₁, hrun₂]
                    have hds : doubleSyms (encodeClause (lit :: ls)) =
                        .b1 :: .b1 :: bitToSym neg :: bitToSym neg ::
                          (doubleSyms (encodeNat v) ++ doubleSyms (encodeClause ls)) := by
                      simp [encodeClause, encodeList, encodeLit, lit, doubleSyms, bitToSym_true,
                        doubleSyms_append, List.append_assoc]
                    rw [hds]
                    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
            | false =>
              rcases run_eval_nat cnt3 neg xs'' [] w
                  (bitToSym neg :: bitToSym neg :: .b1 :: .b1 :: l) ts hts
                with ⟨k₁, res₁, hres₁⟩
              simp only [List.nil_append, List.append_nil, List.map_nil] at hres₁
              cases res₁ with
              | none =>
                rcases hres₁ with ⟨hk₁, hrej₁, hno₁⟩
                refine ⟨4 + k₁, none, ?_, ?_, ?_⟩
                · have hmul : stepBudget xs''.length w.length * (xs''.length + 1) ≤ B * (xs''.length + 1) :=
                    Nat.mul_le_mul_right _ hB_xs''
                  have hmul2 : B * (xs''.length + 1) + B ≤ B * (xs''.length + 3) := by
                    have : B * (xs''.length + 3) = B * (xs''.length + 1) + B * 2 := by
                      rw [← Nat.mul_add]
                    omega
                  dsimp only [B] at hmul hmul2 hB_ge
                  simp only [List.length_cons] at hmul hmul2 hB_ge ⊢
                  have h3 : xs''.length + 3 = xs''.length + 1 + 1 + 1 := by omega
                  rw [h3] at hmul2
                  omega
                · rw [runSymDTM_add, hpol]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrej₁
                · intro c rest h _
                  cases c with
                  | nil => simp [encodeClause, encodeList] at h
                  | cons l0 ls0 =>
                    simp only [encodeClause, encodeList, encodeLit, List.cons_append,
                      List.append_assoc, List.cons.injEq] at h
                    exact absurd h.2.2 (hno₁ l0.var (encodeClause ls0 ++ rest))
              | some vrt =>
                rcases vrt with ⟨v, rest₁, ts₁⟩
                rcases hres₁ with ⟨hxs'', hts₁, hk₁, hrun₁⟩
                let lit : Literal := Literal.mk v neg
                have hlit_eval : (if neg then !(w.getD v false) else w.getD v false) =
                    evalLit lit (bitstringToAssignment w) := rfl
                have hrest₁_len : rest₁.length ≤ n := by
                  have := congrArg List.length hxs''
                  simp only [List.length_append, encodeNat_length] at this
                  simp only [List.length_cons] at hxs
                  omega
                have hB_rest₁ : stepBudget rest₁.length w.length ≤ B :=
                  stepBudget_mono (by
                    have := congrArg List.length hxs''
                    simp only [List.length_append, List.length_cons] at this ⊢
                    omega)
                rcases ih rest₁ hrest₁_len ⟨cnt3.val + 1, by omega⟩
                    (evalLit lit (bitstringToAssignment w)) w
                    ((doubleSyms (encodeNat v)).reverse ++ bitToSym neg :: bitToSym neg :: .b1 :: .b1 :: l)
                    ts₁ hts₁ with ⟨k₂, res₂, hres₂⟩
                cases res₂ with
                | none =>
                  rcases hres₂ with ⟨hk₂, hrej₂, hno₂⟩
                  refine ⟨4 + k₁ + k₂, none, ?_, ?_, ?_⟩
                  · have hm1 : stepBudget xs''.length w.length * (encodeNat v).length ≤ B * (encodeNat v).length :=
                      Nat.mul_le_mul_right _ hB_xs''
                    have hm2 : stepBudget rest₁.length w.length * (rest₁.length + 1) ≤ B * (rest₁.length + 1) :=
                      Nat.mul_le_mul_right _ hB_rest₁
                    have hlen_tot : (true :: neg :: xs'').length = 2 + (encodeNat v).length + rest₁.length := by
                      rw [hxs'']; simp; omega
                    have hsum : B + B * (encodeNat v).length + B * (rest₁.length + 1) =
                        B * (2 + (encodeNat v).length + rest₁.length) := by
                      have : 1 + (encodeNat v).length + (rest₁.length + 1) = 2 + (encodeNat v).length + rest₁.length := by omega
                      calc B + B * (encodeNat v).length + B * (rest₁.length + 1)
                          = B * 1 + B * (encodeNat v).length + B * (rest₁.length + 1) := by simp
                        _ = B * (1 + (encodeNat v).length + (rest₁.length + 1)) := by
                              rw [← Nat.mul_add, ← Nat.mul_add]
                        _ = B * (2 + (encodeNat v).length + rest₁.length) := by rw [this]
                    have hle_succ : B * (true :: neg :: xs'').length ≤ B * ((true :: neg :: xs'').length + 1) :=
                      Nat.mul_le_mul_left B (Nat.le_succ _)
                    rw [← hlen_tot] at hsum
                    dsimp only [B] at hm1 hm2 hB_ge hsum hle_succ
                    omega
                  · rw [runSymDTM_add, runSymDTM_add, hpol]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hrun₁, hlit_eval]
                    exact hrej₂
                  · intro c rest h hclen
                    cases c with
                    | nil => simp [encodeClause, encodeList] at h
                    | cons l0 ls0 =>
                      simp only [encodeClause, encodeList, encodeLit, List.cons_append,
                        List.append_assoc, List.cons.injEq] at h
                      have hpf := encodeNat_prefix_free (hxs''.symm.trans h.2.2)
                      have hl0_eq : l0 = lit := by
                        cases l0 with
                        | mk v0 neg0 =>
                          simp only at h hpf
                          have hv : v0 = v := hpf.1.symm; have hn : neg0 = neg := h.2.1.symm; subst hv; subst hn; rfl
                      rw [hl0_eq]
                      have hfalse := hno₂ ls0 rest hpf.2 (by simp [cnt3] at hclen ⊢; omega)
                      simpa [evalClause] using hfalse
                | some crt =>
                  rcases crt with ⟨ls, rest₂, ts₂⟩
                  rcases hres₂ with ⟨hrest₁_eq, hls_len, heval_ls, hts₂, hk₂, hrun₂⟩
                  refine ⟨4 + k₁ + k₂, some (lit :: ls, rest₂, ts₂), ?_, ?_, ?_, hts₂, ?_, ?_⟩
                  · simp [encodeClause, encodeList, encodeLit, lit, hxs'', hrest₁_eq, List.append_assoc]
                  · simp [cnt3] at hls_len ⊢; omega
                  · simpa [evalClause] using heval_ls
                  · have hm1 : stepBudget xs''.length w.length * (encodeNat v).length ≤ B * (encodeNat v).length :=
                      Nat.mul_le_mul_right _ hB_xs''
                    have hm2 : stepBudget rest₁.length w.length * (encodeClause ls).length ≤ B * (encodeClause ls).length :=
                      Nat.mul_le_mul_right _ hB_rest₁
                    have hcl : (encodeClause (lit :: ls)).length = 2 + (encodeNat v).length + (encodeClause ls).length := by
                      simp [encodeClause, encodeList, encodeLit, lit]; omega
                    have hsum : B * 2 + B * (encodeNat v).length + B * (encodeClause ls).length =
                        B * (2 + (encodeNat v).length + (encodeClause ls).length) := by
                      rw [← Nat.mul_add, ← Nat.mul_add]
                    rw [hcl]
                    dsimp only [B] at hm1 hm2 hB_ge hsum
                    omega
                  · rw [runSymDTM_add, runSymDTM_add, hpol]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hrun₁, hlit_eval, hrun₂]
                    have hds : doubleSyms (encodeClause (lit :: ls)) =
                        .b1 :: .b1 :: bitToSym neg :: bitToSym neg ::
                          (doubleSyms (encodeNat v) ++ doubleSyms (encodeClause ls)) := by
                      simp [encodeClause, encodeList, encodeLit, lit, doubleSyms, bitToSym_true,
                        doubleSyms_append, List.append_assoc]
                    rw [hds]
                    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
        · -- cnt.val = 3: a 4th literal is rejected (enforcing Is3CNF)
          refine ⟨1, none, ?_, ?_, ?_⟩
          · exact le_stepBudget_mul 1 _ _ _ (by omega) (by simp)
          · simp only [runSymDTM, doubleSyms, bitToSym_true, List.cons_append, List.append_assoc, mkTape_cons]
            rw [step_vState (.clause_tag cnt sat) (by constructor <;> intro h <;> cases h)]
            simp [vTrans, hcnt]
          · intro c rest h hclen
            cases c with
            | nil => simp [encodeClause, encodeList] at h
            | cons _ _ => simp at hclen; omega

/-- Unified halting, soundness, and completeness theorem for `cnf_tag` over any `xs : Bitstring`. -/
private theorem run_cnf_tag (n : Nat) :
    ∀ (xs : Bitstring), xs.length ≤ n →
    ∀ (w : Bitstring) (l ts : List Sym), AllBlank ts →
      ∃ k ≤ stepBudget xs.length w.length * (xs.length + 1),
        let st := (runSymDTM satVerifier k
          { state := vToFin .cnf_tag
            tape := mkTape l (doubleSyms xs ++ [.sep, .sep] ++ w.map bitToSym ++ ts) }).state
        (st = vToFin .accept ∨ st = vToFin .reject) ∧
        (st = vToFin .accept ↔
          ∃ φ : CNF, encodeCNF φ = xs ∧ Is3CNF φ ∧ evalCNF φ (bitstringToAssignment w) = true) := by
  induction n with
  | zero =>
    intro xs hxs w l ts _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨1, le_stepBudget_mul 1 _ _ _ (by omega) (by omega), Or.inr ?_, ?_⟩
    · simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
      rw [step_vState .cnf_tag (by decide)]; rfl
    · constructor
      · intro hacc
        have hrej : (runSymDTM satVerifier 1
          { state := vToFin .cnf_tag
            tape := mkTape l (doubleSyms [] ++ [.sep, .sep] ++ w.map bitToSym ++ ts) }).state = vToFin .reject := by
          simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
          rw [step_vState .cnf_tag (by decide)]; rfl
        rw [hrej] at hacc
        exact absurd (vToFin_inj hacc) (by decide)
      · rintro ⟨φ, hφ, _, _⟩
        have hgt := length_encodeList_ge encodeClause φ
        simp only [encodeCNF] at hφ
        rw [hφ] at hgt
        simp at hgt
  | succ n ih =>
    intro xs hxs w l ts hts
    cases xs with
    | nil =>
      refine ⟨1, le_stepBudget_mul 1 _ _ _ (by omega) (by omega), Or.inr ?_, ?_⟩
      · simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
        rw [step_vState .cnf_tag (by decide)]; rfl
      · constructor
        · intro hacc
          have hrej : (runSymDTM satVerifier 1
            { state := vToFin .cnf_tag
              tape := mkTape l (doubleSyms [] ++ [.sep, .sep] ++ w.map bitToSym ++ ts) }).state = vToFin .reject := by
            simp only [runSymDTM, doubleSyms, List.nil_append, List.cons_append, mkTape_cons]
            rw [step_vState .cnf_tag (by decide)]; rfl
          rw [hrej] at hacc
          exact absurd (vToFin_inj hacc) (by decide)
        · rintro ⟨φ, hφ, _, _⟩
          have hgt := length_encodeList_ge encodeClause φ
          simp only [encodeCNF] at hφ
          rw [hφ] at hgt
          simp at hgt
    | cons b xs' =>
      cases b with
      | false =>
        cases xs' with
        | nil =>
          refine ⟨3, le_stepBudget_mul 3 _ _ _ (by omega) (by simp), Or.inl ?_, ?_⟩
          · simp only [runSymDTM, doubleSyms, bitToSym_false, List.cons_append, List.nil_append, mkTape_cons]
            rw [step_vState .cnf_tag (by decide)]; simp only [vTrans, symMoveTape]
            rw [step_vState .cnf_end_2 (by decide)]; simp only [vTrans, symMoveTape]
            rw [step_vState .cnf_check_sep (by decide)]; rfl
          · constructor
            · intro _
              exact ⟨[], rfl, (fun _ h => nomatch h), rfl⟩
            · intro _
              simp only [runSymDTM, doubleSyms, bitToSym_false, List.cons_append, List.nil_append, mkTape_cons]
              rw [step_vState .cnf_tag (by decide)]; simp only [vTrans, symMoveTape]
              rw [step_vState .cnf_end_2 (by decide)]; simp only [vTrans, symMoveTape]
              rw [step_vState .cnf_check_sep (by decide)]; rfl
        | cons b' xs'' =>
          have hrej :
              (runSymDTM satVerifier 3
                { state := vToFin .cnf_tag
                  tape := mkTape l (doubleSyms (false :: b' :: xs'') ++ [.sep, .sep] ++ w.map bitToSym ++ ts) }).state =
                vToFin .reject := by
            cases b' <;> (
              simp only [runSymDTM, doubleSyms, bitToSym_false, bitToSym_true, List.cons_append,
                List.append_assoc, mkTape_cons]
              rw [step_vState .cnf_tag (by decide)]; simp only [vTrans, symMoveTape]
              rw [step_vState .cnf_end_2 (by decide)]; simp only [vTrans, symMoveTape]
              rw [step_vState .cnf_check_sep (by decide)]; rfl)
          refine ⟨3, le_stepBudget_mul 3 _ _ _ (by omega) (by simp), Or.inr hrej, ?_⟩
          constructor
          · intro hacc
            rw [hrej] at hacc
            exact absurd (vToFin_inj hacc) (by decide)
          · rintro ⟨φ, hφ, _, _⟩
            cases φ with
            | nil => simp [encodeCNF, encodeList] at hφ
            | cons _ _ => simp [encodeCNF, encodeList] at hφ
      | true =>
        have h2 :
            runSymDTM satVerifier 2
              { state := vToFin .cnf_tag
                tape := mkTape l (doubleSyms (true :: xs') ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } =
            { state := vToFin (.clause_tag ⟨0, by decide⟩ false)
              tape := mkTape (.b1 :: .b1 :: l)
                        (doubleSyms xs' ++ [.sep, .sep] ++ w.map bitToSym ++ ts) } := by
          simp only [runSymDTM, doubleSyms, bitToSym_true, List.cons_append, List.append_assoc, mkTape_cons]
          rw [step_vState .cnf_tag (by decide)]; simp only [vTrans, symMoveTape]
          rw [step_vState .cnf_clause_2 (by decide)]
          simp only [vTrans, symMoveTape_right_mkTape, List.append_assoc, List.cons_append, List.nil_append]
        let B := stepBudget (true :: xs').length w.length
        have hB_ge : 12 ≤ B := by dsimp only [B]; unfold stepBudget; omega
        have hB_xs' : stepBudget xs'.length w.length ≤ B := stepBudget_mono (by simp)
        rcases run_clause_tag xs'.length xs' (Nat.le_refl _) ⟨0, by decide⟩ false w
            (.b1 :: .b1 :: l) ts hts with ⟨k₁, res₁, hres₁⟩
        cases res₁ with
        | none =>
          rcases hres₁ with ⟨hk₁, hrej₁, hno₁⟩
          refine ⟨2 + k₁, ?_, Or.inr (by rw [runSymDTM_add, h2]; exact hrej₁), ?_⟩
          · have hm1 : stepBudget xs'.length w.length * (xs'.length + 1) ≤ B * (xs'.length + 1) :=
              Nat.mul_le_mul_right _ hB_xs'
            dsimp only [B] at hm1 hB_ge
            simp only [List.length_cons] at hm1 hB_ge ⊢
            rw [Nat.mul_succ]
            omega
          · constructor
            · intro hacc
              rw [runSymDTM_add, h2, hrej₁] at hacc
              exact absurd (vToFin_inj hacc) (by decide)
            · rintro ⟨φ, hφ, h3, heval⟩
              cases φ with
              | nil => simp [encodeCNF, encodeList] at hφ
              | cons c cs =>
                simp only [encodeCNF, encodeList, List.cons_append, List.cons.injEq] at hφ
                have hc3 : c.length ≤ 3 := h3 c (by simp)
                have hceval : evalClause c (bitstringToAssignment w) = true := by
                  simp only [evalCNF, Bool.and_eq_true] at heval
                  exact heval.1
                have hfalse := hno₁ c (encodeCNF cs) hφ.2.symm (by simp; omega)
                simp [hceval] at hfalse
        | some crt =>
          rcases crt with ⟨c, rest, ts'⟩
          rcases hres₁ with ⟨hxs'_eq, hc_len, hc_eval, hts', hk₁, hrun₁⟩
          have hrest_le : rest.length ≤ n := by
            have := congrArg List.length hxs'_eq
            have hgt := length_encodeList_ge encodeLit c
            simp only [encodeClause, List.length_append] at this
            simp only [List.length_cons] at hxs
            omega
          have hB_rest : stepBudget rest.length w.length ≤ B :=
            stepBudget_mono (by
              have := congrArg List.length hxs'_eq
              simp only [List.length_append, List.length_cons] at this ⊢
              omega)
          rcases ih rest hrest_le w ((doubleSyms (encodeClause c)).reverse ++ .b1 :: .b1 :: l) ts' hts'
            with ⟨k₂, hk₂, hhalt₂, hiff₂⟩
          refine ⟨2 + k₁ + k₂, ?_, ?_, ?_⟩
          · have hm1 : stepBudget xs'.length w.length * (encodeClause c).length ≤ B * (encodeClause c).length :=
              Nat.mul_le_mul_right _ hB_xs'
            have hm2 : stepBudget rest.length w.length * (rest.length + 1) ≤ B * (rest.length + 1) :=
              Nat.mul_le_mul_right _ hB_rest
            have hlen_tot : (true :: xs').length + 1 = 1 + (encodeClause c).length + (rest.length + 1) := by
              rw [hxs'_eq]; simp; omega
            have hsum : B + B * (encodeClause c).length + B * (rest.length + 1) =
                B * (1 + (encodeClause c).length + (rest.length + 1)) := by
              calc B + B * (encodeClause c).length + B * (rest.length + 1)
                  = B * 1 + B * (encodeClause c).length + B * (rest.length + 1) := by simp
                _ = B * (1 + (encodeClause c).length + (rest.length + 1)) := by
                      rw [← Nat.mul_add, ← Nat.mul_add]
            rw [hlen_tot]
            dsimp only [B] at hm1 hm2 hB_ge hsum
            omega
          · rw [runSymDTM_add, runSymDTM_add, h2, hrun₁]
            exact hhalt₂
          · rw [runSymDTM_add, runSymDTM_add, h2, hrun₁, hiff₂]
            constructor
            · rintro ⟨φ', hφ', h3', heval'⟩
              refine ⟨c :: φ', ?_, ?_, ?_⟩
              · simp only [encodeCNF, encodeList] at hφ' ⊢; simp [hxs'_eq, hφ']
              · intro cl hcl
                simp only [List.mem_cons] at hcl
                rcases hcl with rfl | hmem
                · simp at hc_len; exact hc_len
                · exact h3' cl hmem
              · simp only [evalCNF, Bool.and_eq_true]
                exact ⟨by simpa using hc_eval, heval'⟩
            · rintro ⟨φ, hφ, h3, heval⟩
              cases φ with
              | nil => simp [encodeCNF, encodeList] at hφ
              | cons c₂ cs₂ =>
                simp only [encodeCNF, encodeList, List.cons_append, List.cons.injEq] at hφ
                have hpf := encodeClause_prefix_free (hxs'_eq.symm.trans hφ.2.symm)
                refine ⟨cs₂, hpf.2.symm, fun cl hcl => h3 cl (List.mem_cons_of_mem c₂ hcl), ?_⟩
                simp only [evalCNF, Bool.and_eq_true] at heval
                exact heval.2

/-! ## Polynomial Time Bound & Main Theorem (`threeSAT_inNP`) -/

/-- Quadratic time bound for `satVerifier` as a function of `(encodePair x w).length`. -/
def satVerifierTime (n : Nat) : Nat :=
  8 * (n + 1) ^ 2 + 32

theorem satVerifierTime_poly : PolyBound satVerifierTime := by
  refine ⟨64, 2, ?_⟩
  intro n
  unfold satVerifierTime
  have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]; omega
  have h2 : n ≤ n ^ 2 + 1 := by
    cases n with
    | zero => decide
    | succ m =>
      have : (m + 1) * 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left (m + 1) (by omega)
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at this ⊢
      omega
  rw [h1]
  omega

/-- `satVerifier` halts on every `encodePair x w` within `satVerifierTime (encodePair x w).length`
steps and accepts iff `x = encodeCNF φ` for some 3-CNF `φ` satisfied by `w`. -/
theorem satVerifier_correct (x w : Bitstring) :
    symHaltsIn satVerifier (satVerifierTime (encodePair x w).length) (encodePair x w) = true ∧
    (symAcceptsIn satVerifier (satVerifierTime (encodePair x w).length) (encodePair x w) = true ↔
      ∃ φ : CNF, encodeCNF φ = x ∧ Is3CNF φ ∧ evalCNF φ (bitstringToAssignment w) = true) := by
  rcases run_cnf_tag x.length x (Nat.le_refl _) w [.blank] [] allBlank_nil
    with ⟨k, hk, hhalt, hiff⟩
  have hpair_len : (encodePair x w).length = 2 * x.length + 2 + w.length := by
    unfold encodePair
    have hflat : (x.flatMap fun b => [b, b]).length = 2 * x.length := by
      have := doubleSyms_length x
      rw [doubleSyms_eq_flatMap, List.length_map] at this
      exact this
    simp [List.length_append, hflat]
    omega
  let N := (encodePair x w).length
  have hk_total : (4 * x.length + 4) + k ≤ satVerifierTime N := by
    have hB : stepBudget x.length w.length ≤ 2 * N + 12 := by
      unfold stepBudget
      dsimp only [N]
      omega
    have hxN : x.length + 1 ≤ N := by
      dsimp only [N]; omega
    have hk_le : k ≤ (2 * N + 12) * N :=
      Nat.le_trans hk (Nat.mul_le_mul hB hxN)
    have hmul : (2 * N + 12) * N = 2 * (N * N) + 12 * N := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hsq : (N + 1) ^ 2 = N * N + 2 * N + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]; omega
    unfold satVerifierTime
    rw [hsq]
    dsimp only [N] at hpair_len hk_le hmul ⊢
    omega
  have hrun_k :
      runSymDTM satVerifier ((4 * x.length + 4) + k)
        (symInitConfig satVerifier (encodePair x w)) =
      runSymDTM satVerifier k
        { state := vToFin .cnf_tag
          tape := mkTape [.blank] (doubleSyms x ++ [.sep, .sep] ++ w.map bitToSym ++ []) } := by
    rw [runSymDTM_add, pass0_correct]
    simp
  have hstate_eq :
      (runSymDTM satVerifier (satVerifierTime N)
        (symInitConfig satVerifier (encodePair x w))).state =
      (runSymDTM satVerifier k
        { state := vToFin .cnf_tag
          tape := mkTape [.blank] (doubleSyms x ++ [.sep, .sep] ++ w.map bitToSym ++ []) }).state := by
    have hsplit : satVerifierTime N = ((4 * x.length + 4) + k) + (satVerifierTime N - ((4 * x.length + 4) + k)) := by
      omega
    rw [hsplit, runSymDTM_add, hrun_k]
    have hhalt' :
        (runSymDTM satVerifier k
          { state := vToFin .cnf_tag
            tape := mkTape [.blank] (doubleSyms x ++ [.sep, .sep] ++ w.map bitToSym ++ []) }).state =
          satVerifier.accept ∨
        (runSymDTM satVerifier k
          { state := vToFin .cnf_tag
            tape := mkTape [.blank] (doubleSyms x ++ [.sep, .sep] ++ w.map bitToSym ++ []) }).state =
          satVerifier.reject := hhalt
    rw [runSymDTM_halted satVerifier _ _ hhalt']
  constructor
  · unfold symHaltsIn
    dsimp only [N] at hstate_eq
    rw [hstate_eq]
    rcases hhalt with hA | hR
    · rw [hA]
      exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr rfl))
    · rw [hR]
      exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr rfl))
  · unfold symAcceptsIn
    dsimp only [N] at hstate_eq
    rw [hstate_eq]
    change ((runSymDTM satVerifier k
      { state := vToFin .cnf_tag
        tape := mkTape [.blank] (doubleSyms x ++ [.sep, .sep] ++ w.map bitToSym ++ []) }).state ==
      vToFin .accept) = true ↔ _
    rw [beq_iff_eq]
    exact hiff

/-- **Theorem (`3-SAT ∈ NP`)**: `ThreeSATLang` belongs to `InNP`, witnessed by the compiled
polynomial-time binary DTM `compileSymDTM satVerifier`. -/
theorem threeSAT_inNP : InNP ThreeSATLang := by
  refine symDTM_inNP satVerifier satVerifierTime (fun n => n)
    satVerifierTime_poly ⟨1, 1, fun n => by simp⟩
    (fun x w => (satVerifier_correct x w).1) ?_
  intro x
  constructor
  · rintro ⟨φ, rfl, h3, hsat⟩
    rcases (satisfiable_iff_fin_assignment φ).mp hsat with ⟨w, hwlen, heval⟩
    refine ⟨w, ?_, (satVerifier_correct (encodeCNF φ) w).2.mpr ⟨φ, rfl, h3, heval⟩⟩
    rw [hwlen]
    exact cnfMaxVar_le_encodeCNF_length φ
  · rintro ⟨w, _, hacc⟩
    rcases (satVerifier_correct x w).2.mp hacc with ⟨φ, henc, h3, heval⟩
    exact ⟨φ, henc, h3, ⟨bitstringToAssignment w, heval⟩⟩

end Theory.Ground.SATVerifier
