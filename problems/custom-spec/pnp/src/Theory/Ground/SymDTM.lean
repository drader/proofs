import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions

/-!
# Ground Theory — 8-Symbol Turing Machine Compiler (`SymDTM` → `Core.Defs.DTM`)

Provides an 8-symbol Deterministic Turing Machine (`SymDTM`) with dedicated
separator, mark, and cursor symbols (`blank`, `b0`, `b1`, `sep`, `m0`, `m1`, `c0`, `c1`),
and compiles any `SymDTM` into a standard 3-symbol `Core.Defs.DTM` with:
- A 13-state quadratic-time preamble expanding binary input `x` into 3-bit cells
- A constant-factor (≤ 7 steps/step) step simulator preserving `TapeEquiv`
- Polynomial-time transfer theorems `symDTM_inP` and `symDTM_inNP`
-/

namespace Theory.Ground.SymDTM

open Core.Defs
open Theory.Ground.Basic
open Theory.Ground.PSubsetNP
open Theory.Ground.Reductions

/-! ## 8-Symbol Alphabet & 3-Bit Encoding -/

/-- 8-symbol tape alphabet for structured polynomial-time Turing machines. -/
inductive Sym where
  | blank
  | b0
  | b1
  | sep
  | m0
  | m1
  | c0
  | c1
  deriving DecidableEq, Repr

/-- Encode a `Sym` into 3 binary `TapeSymbol`s (`blank` maps to 3 blanks;
all 7 non-blank symbols map to distinct non-zero 3-bit triples). -/
def symCode : Sym → TapeSymbol × TapeSymbol × TapeSymbol
  | Sym.blank => (TapeSymbol.blank, TapeSymbol.blank, TapeSymbol.blank)
  | Sym.b0    => (TapeSymbol.bit false, TapeSymbol.bit false, TapeSymbol.bit true)
  | Sym.b1    => (TapeSymbol.bit false, TapeSymbol.bit true,  TapeSymbol.bit false)
  | Sym.sep   => (TapeSymbol.bit false, TapeSymbol.bit true,  TapeSymbol.bit true)
  | Sym.m0    => (TapeSymbol.bit true,  TapeSymbol.bit false, TapeSymbol.bit false)
  | Sym.m1    => (TapeSymbol.bit true,  TapeSymbol.bit false, TapeSymbol.bit true)
  | Sym.c0    => (TapeSymbol.bit true,  TapeSymbol.bit true,  TapeSymbol.bit false)
  | Sym.c1    => (TapeSymbol.bit true,  TapeSymbol.bit true,  TapeSymbol.bit true)

/-- Decode a 3-symbol block back to `Sym`. -/
def decodeSym : TapeSymbol → TapeSymbol → TapeSymbol → Sym
  | TapeSymbol.bit false, TapeSymbol.bit false, TapeSymbol.bit true  => Sym.b0
  | TapeSymbol.bit false, TapeSymbol.bit true,  TapeSymbol.bit false => Sym.b1
  | TapeSymbol.bit false, TapeSymbol.bit true,  TapeSymbol.bit true  => Sym.sep
  | TapeSymbol.bit true,  TapeSymbol.bit false, TapeSymbol.bit false => Sym.m0
  | TapeSymbol.bit true,  TapeSymbol.bit false, TapeSymbol.bit true  => Sym.m1
  | TapeSymbol.bit true,  TapeSymbol.bit true,  TapeSymbol.bit false => Sym.c0
  | TapeSymbol.bit true,  TapeSymbol.bit true,  TapeSymbol.bit true  => Sym.c1
  | _, _, _ => Sym.blank

theorem decodeSym_symCode (s : Sym) :
    decodeSym (symCode s).1 (symCode s).2.1 (symCode s).2.2 = s := by
  cases s <;> rfl

/-- Encode a `Sym` as a 3-element list of `TapeSymbol`s. -/
def symToList (s : Sym) : List TapeSymbol :=
  let (a, b, c) := symCode s
  [a, b, c]

/-- Encode a `Sym` in reverse order (for the reversed left tape stack). -/
def symToListRev (s : Sym) : List TapeSymbol :=
  let (a, b, c) := symCode s
  [c, b, a]

/-- Encode a list of `Sym`s to binary tape symbols. -/
def encodeSymList : List Sym → List TapeSymbol
  | [] => []
  | s :: ss => symToList s ++ encodeSymList ss

/-- Encode a reversed left-tape list of `Sym`s to binary tape symbols. -/
def encodeSymListRev : List Sym → List TapeSymbol
  | [] => []
  | s :: ss => symToListRev s ++ encodeSymListRev ss

/-! ## 8-Symbol Machine Model -/

/-- Two-sided zipper tape over `Sym`. -/
structure SymTape where
  left : List Sym
  head : Sym
  right : List Sym
  deriving DecidableEq, Repr

/-- Deterministic Turing Machine over the 8-symbol alphabet `Sym`. -/
structure SymDTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  transition : Fin numStates → Sym → Fin numStates × Sym × Move

/-- Configuration of a `SymDTM`. -/
structure SymConfig (M : SymDTM) where
  state : Fin M.numStates
  tape : SymTape

/-- Move the head on a `SymTape`. -/
def symMoveTape (t : SymTape) (s : Sym) (m : Move) : SymTape :=
  match m with
  | Move.stay => { t with head := s }
  | Move.left =>
    match t.left with
    | [] => { left := [], head := Sym.blank, right := s :: t.right }
    | l :: ls => { left := ls, head := l, right := s :: t.right }
  | Move.right =>
    match t.right with
    | [] => { left := s :: t.left, head := Sym.blank, right := [] }
    | r :: rs => { left := s :: t.left, head := r, right := rs }

/-- Single step of a `SymDTM`; `accept` and `reject` are absorbing. -/
def symStep (M : SymDTM) (cfg : SymConfig M) : SymConfig M :=
  if cfg.state = M.accept ∨ cfg.state = M.reject then
    cfg
  else
    let (nextState, writeSym, dir) := M.transition cfg.state cfg.tape.head
    { state := nextState, tape := symMoveTape cfg.tape writeSym dir }

/-- Run a `SymDTM` for `t` steps. -/
def runSymDTM (M : SymDTM) : Nat → SymConfig M → SymConfig M
  | 0, cfg => cfg
  | t + 1, cfg => runSymDTM M t (symStep M cfg)

/-- Convert a Boolean to `Sym.b0` / `Sym.b1`. -/
def bitToSym (b : Bool) : Sym :=
  if b then Sym.b1 else Sym.b0

/-- Initial `SymTape` for a binary input string `x`. -/
def symInitTape (x : Bitstring) : SymTape :=
  match x with
  | [] => { left := [], head := Sym.blank, right := [] }
  | b :: bs => { left := [], head := bitToSym b, right := bs.map bitToSym }

/-- Initial configuration of a `SymDTM` on input `x`. -/
def symInitConfig (M : SymDTM) (x : Bitstring) : SymConfig M :=
  { state := M.start, tape := symInitTape x }

/-- Returns `true` iff `M` is in `accept` after `t` steps on `x`. -/
def symAcceptsIn (M : SymDTM) (t : Nat) (x : Bitstring) : Bool :=
  (runSymDTM M t (symInitConfig M x)).state == M.accept

/-- Returns `true` iff `M` has halted after `t` steps on `x`. -/
def symHaltsIn (M : SymDTM) (t : Nat) (x : Bitstring) : Bool :=
  let s := (runSymDTM M t (symInitConfig M x)).state
  s == M.accept || s == M.reject

/-- `SymDTM` decision in time `T`. -/
def SymDecidesInTime (M : SymDTM) (T : Nat → Nat) (L : DecisionLanguage) : Prop :=
  ∀ x : Bitstring,
    symHaltsIn M (T x.length) x = true ∧ (L x ↔ symAcceptsIn M (T x.length) x = true)

theorem symStep_halted (M : SymDTM) (cfg : SymConfig M)
    (h : cfg.state = M.accept ∨ cfg.state = M.reject) :
    symStep M cfg = cfg := by
  simp [symStep, h]

theorem runSymDTM_halted (M : SymDTM) (k : Nat) (cfg : SymConfig M)
    (h : cfg.state = M.accept ∨ cfg.state = M.reject) :
    runSymDTM M k cfg = cfg := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runSymDTM, symStep_halted M cfg h, ih]

theorem runSymDTM_add (M : SymDTM) (t₁ t₂ : Nat) (cfg : SymConfig M) :
    runSymDTM M (t₁ + t₂) cfg = runSymDTM M t₂ (runSymDTM M t₁ cfg) := by
  induction t₁ generalizing cfg with
  | zero => simp [runSymDTM]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    simp only [runSymDTM]
    exact ih (symStep M cfg)

/-! ## Tape Encoding Invariant -/

/-- Canonical binary `Tape` representation of a `SymTape`. -/
def encodeSymTape (st : SymTape) : Tape :=
  let (a, b, c) := symCode st.head
  { left := encodeSymListRev st.left
    head := a
    right := b :: c :: encodeSymList st.right }

/-- Number of micro-states allocated per `SymDTM` state (46 micro-states). -/
abbrev blockSize : Nat := 46

/-- Preamble uses states `0..12` (13 states). -/
abbrev preambleSize : Nat := 13

/-- Total number of states in the compiled binary `DTM`. -/
def compileNumStates (M : SymDTM) : Nat :=
  preambleSize + M.numStates * blockSize

private def symToIdx : Sym → Nat
  | Sym.blank => 0
  | Sym.b0    => 1
  | Sym.b1    => 2
  | Sym.sep   => 3
  | Sym.m0    => 4
  | Sym.m1    => 5
  | Sym.c0    => 6
  | Sym.c1    => 7

private def idxToSym : Nat → Sym
  | 0 => Sym.blank
  | 1 => Sym.b0
  | 2 => Sym.b1
  | 3 => Sym.sep
  | 4 => Sym.m0
  | 5 => Sym.m1
  | 6 => Sym.c0
  | _ => Sym.c1

private theorem idxToSym_symToIdx (s : Sym) : idxToSym (symToIdx s) = s := by
  cases s <;> rfl

private def moveToIdx : Move → Nat
  | Move.left  => 0
  | Move.stay  => 1
  | Move.right => 2

private def idxToMove : Nat → Move
  | 0 => Move.left
  | 1 => Move.stay
  | _ => Move.right

private theorem idxToMove_moveToIdx (m : Move) : idxToMove (moveToIdx m) = m := by
  cases m <;> rfl

private def tapeSymToIdx : TapeSymbol → Nat
  | TapeSymbol.blank     => 0
  | TapeSymbol.bit false => 1
  | TapeSymbol.bit true  => 2

private def idxToTapeSym : Nat → TapeSymbol
  | 0 => TapeSymbol.blank
  | 1 => TapeSymbol.bit false
  | _ => TapeSymbol.bit true

private theorem idxToTapeSym_tapeSymToIdx (s : TapeSymbol) :
    idxToTapeSym (tapeSymToIdx s) = s := by
  cases s with
  | blank => rfl
  | bit b => cases b <;> rfl

/-- Helper to construct a preamble state `Fin (compileNumStates M)`. -/
def pState (M : SymDTM) (k : Nat) (hk : k < preambleSize := by dsimp [preambleSize]; omega) :
    Fin (compileNumStates M) :=
  ⟨k, by unfold compileNumStates; omega⟩

/-- Helper to construct a simulation state `(q, offset)` inside `Fin (compileNumStates M)`. -/
def sState (M : SymDTM) (q : Fin M.numStates) (off : Nat) (hoff : off < blockSize := by dsimp [blockSize]; omega) :
    Fin (compileNumStates M) :=
  ⟨preambleSize + q.val * blockSize + off, by
    unfold compileNumStates blockSize at *
    have hq := q.isLt
    have : q.val * 46 + 46 ≤ M.numStates * 46 := by
      have := Nat.mul_le_mul_right 46 (Nat.succ_le_of_lt hq)
      omega
    omega⟩

theorem sState_inj (M : SymDTM) {q₁ q₂ : Fin M.numStates}
    (h : sState M q₁ 0 = sState M q₂ 0) : q₁ = q₂ := by
  have hv := congrArg Fin.val h
  simp only [sState, blockSize] at hv
  exact Fin.ext (by omega)

/-- Transition function for the 13-state preamble (`0..12`). -/
def preambleTrans (M : SymDTM) (k : Nat) (sym : TapeSymbol) :
    Fin (compileNumStates M) × TapeSymbol × Move :=
  let startSim := sState M M.start 0
  match k with
  | 0 => -- pStart
    match sym with
    | TapeSymbol.blank     => (startSim, TapeSymbol.blank, Move.stay)
    | TapeSymbol.bit false => (pState M 1, TapeSymbol.blank, Move.right)
    | TapeSymbol.bit true  => (pState M 2, TapeSymbol.blank, Move.right)
  | 1 => -- pSkipRem0
    match sym with
    | TapeSymbol.blank => (pState M 3, TapeSymbol.blank, Move.right)
    | TapeSymbol.bit b => (pState M 1, TapeSymbol.bit b, Move.right)
  | 2 => -- pSkipRem1
    match sym with
    | TapeSymbol.blank => (pState M 4, TapeSymbol.blank, Move.right)
    | TapeSymbol.bit b => (pState M 2, TapeSymbol.bit b, Move.right)
  | 3 => -- pSkipOut0
    match sym with
    | TapeSymbol.blank => (pState M 5, TapeSymbol.bit false, Move.right)
    | TapeSymbol.bit b => (pState M 3, TapeSymbol.bit b, Move.right)
  | 4 => -- pSkipOut1
    match sym with
    | TapeSymbol.blank => (pState M 7, TapeSymbol.bit false, Move.right)
    | TapeSymbol.bit b => (pState M 4, TapeSymbol.bit b, Move.right)
  | 5 => -- pWrite0_2
    (pState M 6, TapeSymbol.bit false, Move.right)
  | 6 => -- pWrite0_3
    (pState M 9, TapeSymbol.bit true, Move.left)
  | 7 => -- pWrite1_2
    (pState M 8, TapeSymbol.bit true, Move.right)
  | 8 => -- pWrite1_3
    (pState M 9, TapeSymbol.bit false, Move.left)
  | 9 => -- pBackOut
    match sym with
    | TapeSymbol.blank => (pState M 10, TapeSymbol.blank, Move.left)
    | TapeSymbol.bit b => (pState M 9, TapeSymbol.bit b, Move.left)
  | 10 => -- pCheckRem
    match sym with
    | TapeSymbol.blank => (pState M 11, TapeSymbol.blank, Move.right)
    | TapeSymbol.bit b => (pState M 12, TapeSymbol.bit b, Move.left)
  | 11 => -- pFinish
    (startSim, sym, Move.right)
  | _ => -- 12: pBackRem
    match sym with
    | TapeSymbol.blank => (pState M 0, TapeSymbol.blank, Move.right)
    | TapeSymbol.bit b => (pState M 12, TapeSymbol.bit b, Move.left)

/-- Transition function for a simulation micro-state `(q, off)`. -/
def simTrans (M : SymDTM) (q : Fin M.numStates) (off : Nat) (sym : TapeSymbol) :
    Fin (compileNumStates M) × TapeSymbol × Move :=
  let rej := sState M M.reject 0
  if off = 0 then -- read0
    match sym with
    | TapeSymbol.blank     => (sState M q 1, TapeSymbol.blank, Move.right)
    | TapeSymbol.bit false => (sState M q 2, TapeSymbol.bit false, Move.right)
    | TapeSymbol.bit true  => (sState M q 3, TapeSymbol.bit true, Move.right)
  else if off = 1 then -- read1 blank
    (sState M q 4, sym, Move.right)
  else if off = 2 then -- read1 false
    match sym with
    | TapeSymbol.bit false => (sState M q 5, TapeSymbol.bit false, Move.right)
    | TapeSymbol.bit true  => (sState M q 6, TapeSymbol.bit true, Move.right)
    | TapeSymbol.blank     => (rej, sym, Move.stay)
  else if off = 3 then -- read1 true
    match sym with
    | TapeSymbol.bit false => (sState M q 7, TapeSymbol.bit false, Move.right)
    | TapeSymbol.bit true  => (sState M q 8, TapeSymbol.bit true, Move.right)
    | TapeSymbol.blank     => (rej, sym, Move.stay)
  else if off ≤ 8 then -- read2 (4..8)
    let readSym : Sym :=
      match off with
      | 4 => Sym.blank
      | 5 => decodeSym (TapeSymbol.bit false) (TapeSymbol.bit false) sym
      | 6 => decodeSym (TapeSymbol.bit false) (TapeSymbol.bit true) sym
      | 7 => decodeSym (TapeSymbol.bit true) (TapeSymbol.bit false) sym
      | _ => decodeSym (TapeSymbol.bit true) (TapeSymbol.bit true) sym
    let (q', w, dir) := M.transition q readSym
    let wc := (symCode w).2.2
    let wIdx := symToIdx w
    let dIdx := moveToIdx dir
    (sState M q' (9 + wIdx * 3 + dIdx) (by
      have hw : wIdx < 8 := by cases w <;> decide
      have hd : dIdx < 3 := by cases dir <;> decide
      unfold blockSize; omega), wc, Move.left)
  else if off < 33 then -- write1 (9..32)
    let code := off - 9
    let w := idxToSym (code / 3)
    let dIdx := code % 3
    let (wa, wb, _) := symCode w
    let waIdx := tapeSymToIdx wa
    (sState M q (33 + waIdx * 3 + dIdx) (by
      have hwa : waIdx < 3 := by cases wa with | blank => decide | bit b => cases b <;> decide
      have hd : dIdx < 3 := Nat.mod_lt code (by decide)
      unfold blockSize; omega), wb, Move.left)
  else if off < 42 then -- write0 (33..41)
    let code := off - 33
    let wa := idxToTapeSym (code / 3)
    let dir := idxToMove (code % 3)
    match dir with
    | Move.stay  => (sState M q 0, wa, Move.stay)
    | Move.left  => (sState M q 42, wa, Move.left)
    | Move.right => (sState M q 44, wa, Move.right)
  else if off = 42 then -- moveL1
    (sState M q 43, sym, Move.left)
  else if off = 43 then -- moveL2
    (sState M q 0, sym, Move.left)
  else if off = 44 then -- moveR1
    (sState M q 45, sym, Move.right)
  else -- 45: moveR2
    (sState M q 0, sym, Move.right)

/-- Compile any 8-symbol `SymDTM` into a standard 3-symbol `Core.Defs.DTM`. -/
def compileSymDTM (M : SymDTM) : DTM where
  numStates := compileNumStates M
  start := pState M 0
  accept := sState M M.accept 0
  reject := sState M M.reject 0
  accept_ne_reject := fun h => M.accept_ne_reject (sState_inj M h)
  transition := fun s sym =>
    if hs : s.val < preambleSize then
      preambleTrans M s.val sym
    else
      let rel := s.val - preambleSize
      let qVal := rel / blockSize
      let off := rel % blockSize
      have hq : qVal < M.numStates := by
        have hlt := s.isLt
        dsimp only [qVal, rel, compileNumStates, blockSize, preambleSize] at *
        omega
      simTrans M ⟨qVal, hq⟩ off sym

/-! ## Helper Lemmas for `compileSymDTM` Transitions -/

private theorem compile_pState_ne_halted (M : SymDTM) (k : Nat) (hk : k < preambleSize) :
    ¬ (pState M k hk = (compileSymDTM M).accept ∨ pState M k hk = (compileSymDTM M).reject) := by
  rintro (h | h)
  · have hv := congrArg Fin.val h
    simp only [pState, compileSymDTM, sState] at hv
    omega
  · have hv := congrArg Fin.val h
    simp only [pState, compileSymDTM, sState] at hv
    omega

private theorem step_pState (M : SymDTM) (k : Nat) (hk : k < preambleSize) (t : Tape) :
    stepConfig (compileSymDTM M) { state := pState M k hk, tape := t } =
      let (ns, ws, dir) := preambleTrans M k t.head
      { state := ns, tape := moveTape t ws dir } := by
  have hnh := compile_pState_ne_halted M k hk
  unfold stepConfig
  dsimp only
  split
  · exact absurd ‹_› hnh
  · dsimp only [compileSymDTM, pState]
    simp only [hk, ↓reduceDIte]

private theorem compile_sState_ne_halted (M : SymDTM) (q : Fin M.numStates)
    (off : Nat) (hoff : off < blockSize)
    (h : off ≠ 0 ∨ (q ≠ M.accept ∧ q ≠ M.reject)) :
    ¬ (sState M q off hoff = (compileSymDTM M).accept ∨
       sState M q off hoff = (compileSymDTM M).reject) := by
  dsimp only [blockSize] at hoff
  rintro (heq | heq)
  · have hv := congrArg Fin.val heq
    simp only [sState, compileSymDTM, blockSize, preambleSize] at hv
    rcases h with hne | ⟨hna, _⟩
    · omega
    · exact hna (Fin.ext (by omega))
  · have hv := congrArg Fin.val heq
    simp only [sState, compileSymDTM, blockSize, preambleSize] at hv
    rcases h with hne | ⟨_, hnr⟩
    · omega
    · exact hnr (Fin.ext (by omega))

private theorem step_sState (M : SymDTM) (q : Fin M.numStates)
    (off : Nat) (hoff : off < blockSize)
    (h : off ≠ 0 ∨ (q ≠ M.accept ∧ q ≠ M.reject)) (t : Tape) :
    stepConfig (compileSymDTM M) { state := sState M q off hoff, tape := t } =
      let (ns, ws, dir) := simTrans M q off t.head
      { state := ns, tape := moveTape t ws dir } := by
  have hnh := compile_sState_ne_halted M q off hoff h
  have hge : ¬ (sState M q off hoff).val < preambleSize := by
    simp only [sState]; omega
  have hdiv : ((sState M q off hoff).val - preambleSize) / blockSize = q.val := by
    simp only [sState]
    have h1 : preambleSize + q.val * blockSize + off - preambleSize = off + q.val * blockSize := by omega
    rw [h1, Nat.add_mul_div_right _ _ (by unfold blockSize; decide)]
    have h2 : off / blockSize = 0 := Nat.div_eq_of_lt hoff
    omega
  have hmod : ((sState M q off hoff).val - preambleSize) % blockSize = off := by
    simp only [sState]
    have h1 : preambleSize + q.val * blockSize + off - preambleSize = off + q.val * blockSize := by omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  unfold stepConfig
  dsimp only
  split
  · exact absurd ‹_› hnh
  · dsimp only [compileSymDTM]
    simp only [hge, ↓reduceDIte]
    have hqeq : (⟨((sState M q off hoff).val - preambleSize) / blockSize,
        by have hlt := (sState M q off hoff).isLt; dsimp only [compileNumStates, blockSize, preambleSize] at *; omega⟩ : Fin M.numStates) = q :=
      Fin.ext hdiv
    rw [hmod, hqeq]

/-! ## Step Simulation Proof (`SymDTM` → `compileSymDTM`) -/

private theorem symAt_two_blanks (i : Nat) :
    symAt [TapeSymbol.blank, TapeSymbol.blank] i = symAt [] i := by
  have := symAt_blank_replicate 2 i
  simpa [List.replicate, symAt] using this

private theorem run_move_finish (M : SymDTM) (q' : Fin M.numStates) (w : Sym) (dir : Move)
    (st : SymTape) :
    ∃ k ≤ 3,
      (runDTM (compileSymDTM M) k
        { state := sState M q' (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx dir) (by
            have hwa : tapeSymToIdx (symCode w).1 < 3 := by cases w <;> decide
            have hd : moveToIdx dir < 3 := by cases dir <;> decide
            unfold blockSize; omega)
          tape := { left := encodeSymListRev st.left
                    head := (symCode st.head).1
                    right := (symCode w).2.1 :: (symCode w).2.2 :: encodeSymList st.right } }).state =
        sState M q' 0 ∧
      TapeEquiv
        (runDTM (compileSymDTM M) k
          { state := sState M q' (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx dir) (by
              have hwa : tapeSymToIdx (symCode w).1 < 3 := by cases w <;> decide
              have hd : moveToIdx dir < 3 := by cases dir <;> decide
              unfold blockSize; omega)
            tape := { left := encodeSymListRev st.left
                      head := (symCode st.head).1
                      right := (symCode w).2.1 :: (symCode w).2.2 :: encodeSymList st.right } }).tape
        (encodeSymTape (symMoveTape st w dir)) := by
  have hoff_lt : 33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx dir < 42 := by
    have hwa : tapeSymToIdx (symCode w).1 < 3 := by cases w <;> decide
    have hd : moveToIdx dir < 3 := by cases dir <;> decide
    omega
  have hcode_div : (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx dir - 33) / 3 =
      tapeSymToIdx (symCode w).1 := by
    have hd : moveToIdx dir < 3 := by cases dir <;> decide
    omega
  have hcode_mod : (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx dir - 33) % 3 =
      moveToIdx dir := by
    have hd : moveToIdx dir < 3 := by cases dir <;> decide
    omega
  cases dir with
  | stay =>
    refine ⟨1, by decide, ?_, ?_⟩
    · simp only [runDTM]
      rw [step_sState M q' _ _ (Or.inl (by omega))]
      simp only [simTrans, show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 0) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 1) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 2) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 3) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay ≤ 8) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay < 33) by omega,
        hoff_lt, ↓reduceIte, hcode_div, hcode_mod, idxToTapeSym_tapeSymToIdx, idxToMove_moveToIdx]
      rfl
    · simp only [runDTM]
      rw [step_sState M q' _ _ (Or.inl (by omega))]
      simp only [simTrans, show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 0) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 1) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 2) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay = 3) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay ≤ 8) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.stay < 33) by omega,
        hoff_lt, ↓reduceIte, hcode_div, hcode_mod, idxToTapeSym_tapeSymToIdx, idxToMove_moveToIdx,
        moveTape, symMoveTape, encodeSymTape]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | left =>
    refine ⟨3, by decide, ?_, ?_⟩
    · simp only [runDTM]
      rw [step_sState M q' _ _ (Or.inl (by omega))]
      simp only [simTrans, show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 0) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 1) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 2) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 3) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left ≤ 8) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left < 33) by omega,
        hoff_lt, ↓reduceIte, hcode_div, hcode_mod, idxToTapeSym_tapeSymToIdx, idxToMove_moveToIdx]
      rw [step_sState M q' 42 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (42 = 0) by decide, show ¬ (42 = 1) by decide,
        show ¬ (42 = 2) by decide, show ¬ (42 = 3) by decide, show ¬ (42 ≤ 8) by decide,
        show ¬ (42 < 33) by decide, show ¬ (42 < 42) by decide, ↓reduceIte]
      rw [step_sState M q' 43 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (43 = 0) by decide, show ¬ (43 = 1) by decide,
        show ¬ (43 = 2) by decide, show ¬ (43 = 3) by decide, show ¬ (43 ≤ 8) by decide,
        show ¬ (43 < 33) by decide, show ¬ (43 < 42) by decide, show ¬ (43 = 42) by decide, ↓reduceIte]
      rfl
    · simp only [runDTM]
      rw [step_sState M q' _ _ (Or.inl (by omega))]
      simp only [simTrans, show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 0) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 1) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 2) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left = 3) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left ≤ 8) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.left < 33) by omega,
        hoff_lt, ↓reduceIte, hcode_div, hcode_mod, idxToTapeSym_tapeSymToIdx, idxToMove_moveToIdx]
      rw [step_sState M q' 42 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (42 = 0) by decide, show ¬ (42 = 1) by decide,
        show ¬ (42 = 2) by decide, show ¬ (42 = 3) by decide, show ¬ (42 ≤ 8) by decide,
        show ¬ (42 < 33) by decide, show ¬ (42 < 42) by decide, ↓reduceIte]
      rw [step_sState M q' 43 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (43 = 0) by decide, show ¬ (43 = 1) by decide,
        show ¬ (43 = 2) by decide, show ¬ (43 = 3) by decide, show ¬ (43 ≤ 8) by decide,
        show ¬ (43 < 33) by decide, show ¬ (43 < 42) by decide, show ¬ (43 = 42) by decide, ↓reduceIte]
      cases hl : st.left with
      | nil =>
        simp only [symMoveTape, hl, encodeSymTape, encodeSymListRev, encodeSymList, symToList,
          symCode, moveTape]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
      | cons l ls =>
        simp only [symMoveTape, hl, encodeSymTape, encodeSymListRev, encodeSymList,
          symToListRev, symToList, List.cons_append, List.nil_append, moveTape]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | right =>
    refine ⟨3, by decide, ?_, ?_⟩
    · simp only [runDTM]
      rw [step_sState M q' _ _ (Or.inl (by omega))]
      simp only [simTrans, show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 0) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 1) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 2) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 3) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right ≤ 8) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right < 33) by omega,
        hoff_lt, ↓reduceIte, hcode_div, hcode_mod, idxToTapeSym_tapeSymToIdx, idxToMove_moveToIdx]
      rw [step_sState M q' 44 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (44 = 0) by decide, show ¬ (44 = 1) by decide,
        show ¬ (44 = 2) by decide, show ¬ (44 = 3) by decide, show ¬ (44 ≤ 8) by decide,
        show ¬ (44 < 33) by decide, show ¬ (44 < 42) by decide, show ¬ (44 = 42) by decide,
        show ¬ (44 = 43) by decide, ↓reduceIte]
      rw [step_sState M q' 45 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (45 = 0) by decide, show ¬ (45 = 1) by decide,
        show ¬ (45 = 2) by decide, show ¬ (45 = 3) by decide, show ¬ (45 ≤ 8) by decide,
        show ¬ (45 < 33) by decide, show ¬ (45 < 42) by decide, show ¬ (45 = 42) by decide,
        show ¬ (45 = 43) by decide, show ¬ (45 = 44) by decide, ↓reduceIte]
      rfl
    · simp only [runDTM]
      rw [step_sState M q' _ _ (Or.inl (by omega))]
      simp only [simTrans, show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 0) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 1) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 2) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right = 3) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right ≤ 8) by omega,
        show ¬ (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx Move.right < 33) by omega,
        hoff_lt, ↓reduceIte, hcode_div, hcode_mod, idxToTapeSym_tapeSymToIdx, idxToMove_moveToIdx]
      rw [step_sState M q' 44 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (44 = 0) by decide, show ¬ (44 = 1) by decide,
        show ¬ (44 = 2) by decide, show ¬ (44 = 3) by decide, show ¬ (44 ≤ 8) by decide,
        show ¬ (44 < 33) by decide, show ¬ (44 < 42) by decide, show ¬ (44 = 42) by decide,
        show ¬ (44 = 43) by decide, ↓reduceIte]
      rw [step_sState M q' 45 _ (Or.inl (by decide))]
      simp only [simTrans, show ¬ (45 = 0) by decide, show ¬ (45 = 1) by decide,
        show ¬ (45 = 2) by decide, show ¬ (45 = 3) by decide, show ¬ (45 ≤ 8) by decide,
        show ¬ (45 < 33) by decide, show ¬ (45 < 42) by decide, show ¬ (45 = 42) by decide,
        show ¬ (45 = 43) by decide, show ¬ (45 = 44) by decide, ↓reduceIte]
      cases hr : st.right with
      | nil =>
        simp only [symMoveTape, hr, encodeSymTape, encodeSymListRev, encodeSymList,
          symToListRev, List.cons_append, List.nil_append, moveTape, symCode]
        exact ⟨rfl, fun _ => rfl, fun i => (symAt_two_blanks i).symm⟩
      | cons r rs =>
        simp only [symMoveTape, hr, encodeSymTape, encodeSymListRev, encodeSymList,
          symToListRev, symToList, List.cons_append, List.nil_append, moveTape]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private theorem simTrans_1 (M : SymDTM) (q : Fin M.numStates) (sym : TapeSymbol) :
    simTrans M q 1 sym = (sState M q 4, sym, Move.right) := rfl

private theorem simTrans_2_false (M : SymDTM) (q : Fin M.numStates) :
    simTrans M q 2 (TapeSymbol.bit false) = (sState M q 5, TapeSymbol.bit false, Move.right) := rfl

private theorem simTrans_2_true (M : SymDTM) (q : Fin M.numStates) :
    simTrans M q 2 (TapeSymbol.bit true) = (sState M q 6, TapeSymbol.bit true, Move.right) := rfl

private theorem simTrans_3_false (M : SymDTM) (q : Fin M.numStates) :
    simTrans M q 3 (TapeSymbol.bit false) = (sState M q 7, TapeSymbol.bit false, Move.right) := rfl

private theorem simTrans_3_true (M : SymDTM) (q : Fin M.numStates) :
    simTrans M q 3 (TapeSymbol.bit true) = (sState M q 8, TapeSymbol.bit true, Move.right) := rfl

private theorem simTrans_read2 (M : SymDTM) (q : Fin M.numStates) (off : Nat) (sym : TapeSymbol)
    (h4 : 4 ≤ off) (h8 : off ≤ 8) :
    simTrans M q off sym =
      let readSym : Sym :=
        match off with
        | 4 => Sym.blank
        | 5 => decodeSym (TapeSymbol.bit false) (TapeSymbol.bit false) sym
        | 6 => decodeSym (TapeSymbol.bit false) (TapeSymbol.bit true) sym
        | 7 => decodeSym (TapeSymbol.bit true) (TapeSymbol.bit false) sym
        | _ => decodeSym (TapeSymbol.bit true) (TapeSymbol.bit true) sym
      let (q', w, dir) := M.transition q readSym
      (sState M q' (9 + symToIdx w * 3 + moveToIdx dir) (by
        have hw : symToIdx w < 8 := by cases w <;> decide
        have hd : moveToIdx dir < 3 := by cases dir <;> decide
        unfold blockSize; omega), (symCode w).2.2, Move.left) := by
  have hcases : off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 ∨ off = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One step of `SymDTM` is simulated in at most 7 steps of `compileSymDTM M`. -/
theorem simulate_one_step (M : SymDTM) (cfg : SymConfig M) :
    ∃ k ≤ 7,
      (runDTM (compileSymDTM M) k
        { state := sState M cfg.state 0, tape := encodeSymTape cfg.tape }).state =
        sState M (symStep M cfg).state 0 ∧
      TapeEquiv
        (runDTM (compileSymDTM M) k
          { state := sState M cfg.state 0, tape := encodeSymTape cfg.tape }).tape
        (encodeSymTape (symStep M cfg).tape) := by
  rcases cfg with ⟨qs, ⟨tl, th, tr⟩⟩
  by_cases hhalt : qs = M.accept ∨ qs = M.reject
  · refine ⟨0, by decide, ?_, ?_⟩
    · simp only [runDTM, symStep_halted M ⟨qs, ⟨tl, th, tr⟩⟩ hhalt]; rfl
    · simp only [runDTM, symStep_halted M ⟨qs, ⟨tl, th, tr⟩⟩ hhalt]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · have hna : qs ≠ M.accept := fun h => hhalt (Or.inl h)
    have hnr : qs ≠ M.reject := fun h => hhalt (Or.inr h)
    have hstep_eq : symStep M ⟨qs, ⟨tl, th, tr⟩⟩ =
        let (q', w, dir) := M.transition qs th
        { state := q', tape := symMoveTape ⟨tl, th, tr⟩ w dir } := by
      simp [symStep, hhalt]
    rw [hstep_eq]
    rcases htr : M.transition qs th with ⟨q', w, dir⟩
    dsimp only
    have h4 :
        runDTM (compileSymDTM M) 4
          { state := sState M qs 0, tape := encodeSymTape ⟨tl, th, tr⟩ } =
        { state := sState M q' (33 + tapeSymToIdx (symCode w).1 * 3 + moveToIdx dir) (by
            have hwa : tapeSymToIdx (symCode w).1 < 3 := by cases w <;> decide
            have hd : moveToIdx dir < 3 := by cases dir <;> decide
            unfold blockSize; omega)
          tape := { left := encodeSymListRev tl
                    head := (symCode th).1
                    right := (symCode w).2.1 :: (symCode w).2.2 :: encodeSymList tr } } := by
      have hwIdx : symToIdx w < 8 := by cases w <;> decide
      have hdIdx : moveToIdx dir < 3 := by cases dir <;> decide
      have hoff9_lt : 9 + symToIdx w * 3 + moveToIdx dir < 33 := by omega
      have hdiv9 : (9 + symToIdx w * 3 + moveToIdx dir - 9) / 3 = symToIdx w := by omega
      have hmod9 : (9 + symToIdx w * 3 + moveToIdx dir - 9) % 3 = moveToIdx dir := by omega
      cases th <;> (
        simp only [runDTM, encodeSymTape, symCode]
        rw [step_sState M qs 0 _ (Or.inr ⟨hna, hnr⟩)]
        simp only [simTrans, moveTape, ↓reduceIte]
        rw [step_sState M qs _ _ (Or.inl (by decide))]
        simp only [simTrans_1, simTrans_2_false, simTrans_2_true, simTrans_3_false, simTrans_3_true, moveTape]
        rw [step_sState M qs _ _ (Or.inl (by decide))]
        rw [simTrans_read2 M qs _ _ (by decide) (by decide)]
        simp only [decodeSym, htr, moveTape]
        rw [step_sState M q' (9 + symToIdx w * 3 + moveToIdx dir) _ (Or.inl (by omega))]
        simp only [simTrans,
          show ¬ (9 + symToIdx w * 3 + moveToIdx dir = 0) by omega,
          show ¬ (9 + symToIdx w * 3 + moveToIdx dir = 1) by omega,
          show ¬ (9 + symToIdx w * 3 + moveToIdx dir = 2) by omega,
          show ¬ (9 + symToIdx w * 3 + moveToIdx dir = 3) by omega,
          show ¬ (9 + symToIdx w * 3 + moveToIdx dir ≤ 8) by omega,
          hoff9_lt, ↓reduceIte, hdiv9, hmod9, idxToSym_symToIdx, moveTape]
        rfl)
    rcases run_move_finish M q' w dir ⟨tl, th, tr⟩ with ⟨k, hk, hst, hteq⟩
    refine ⟨4 + k, by omega, ?_, ?_⟩
    · rw [runDTM_add, h4]; exact hst
    · rw [runDTM_add, h4]; exact hteq

/-- Observational tape equivalence is preserved by `runDTM`. -/
private theorem runDTM_tapeEquiv (M : DTM) (k : Nat) (c₁ c₂ : Config M)
    (hs : c₁.state = c₂.state) (ht : TapeEquiv c₁.tape c₂.tape) :
    (runDTM M k c₁).state = (runDTM M k c₂).state ∧
    TapeEquiv (runDTM M k c₁).tape (runDTM M k c₂).tape := by
  induction k generalizing c₁ c₂ with
  | zero => exact ⟨hs, ht⟩
  | succ k ih =>
    simp only [runDTM]
    apply ih
    · simp only [stepConfig, hs]
      split
      · exact hs
      · have hh : c₁.tape.head = c₂.tape.head := ht.1
        rw [hh]
    · simp only [stepConfig, hs]
      split
      · exact ht
      · have hh : c₁.tape.head = c₂.tape.head := ht.1
        rw [hh]
        exact moveTape_equiv c₁.tape c₂.tape _ _ ht

private theorem tapeEquiv_trans {t₁ t₂ t₃ : Tape}
    (h₁ : TapeEquiv t₁ t₂) (h₂ : TapeEquiv t₂ t₃) : TapeEquiv t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, fun i => (h₁.2.1 i).trans (h₂.2.1 i), fun i => (h₁.2.2 i).trans (h₂.2.2 i)⟩

/-- Multi-step simulation: `t` steps of `SymDTM` are simulated within `7 * t` steps
of `compileSymDTM M`. -/
theorem simulate_steps (M : SymDTM) (t : Nat) (cfg : SymConfig M) (binTape : Tape)
    (hteq : TapeEquiv binTape (encodeSymTape cfg.tape)) :
    ∃ k ≤ 7 * t,
      (runDTM (compileSymDTM M) k { state := sState M cfg.state 0, tape := binTape }).state =
        sState M (runSymDTM M t cfg).state 0 ∧
      TapeEquiv
        (runDTM (compileSymDTM M) k { state := sState M cfg.state 0, tape := binTape }).tape
        (encodeSymTape (runSymDTM M t cfg).tape) := by
  induction t generalizing cfg binTape with
  | zero =>
    exact ⟨0, by decide, rfl, hteq⟩
  | succ t ih =>
    rcases simulate_one_step M cfg with ⟨k₁, hk₁, hs₁, ht₁⟩
    have htr := runDTM_tapeEquiv (compileSymDTM M) k₁
      { state := sState M cfg.state 0, tape := binTape }
      { state := sState M cfg.state 0, tape := encodeSymTape cfg.tape }
      rfl hteq
    have hs₁' : (runDTM (compileSymDTM M) k₁ { state := sState M cfg.state 0, tape := binTape }).state =
        sState M (symStep M cfg).state 0 := htr.1.trans hs₁
    have ht₁' : TapeEquiv
        (runDTM (compileSymDTM M) k₁ { state := sState M cfg.state 0, tape := binTape }).tape
        (encodeSymTape (symStep M cfg).tape) :=
      tapeEquiv_trans htr.2 ht₁
    rcases ih (symStep M cfg)
        (runDTM (compileSymDTM M) k₁ { state := sState M cfg.state 0, tape := binTape }).tape ht₁'
      with ⟨k₂, hk₂, hs₂, ht₂⟩
    have hcfg : runDTM (compileSymDTM M) k₁ { state := sState M cfg.state 0, tape := binTape } =
        { state := sState M (symStep M cfg).state 0
          tape := (runDTM (compileSymDTM M) k₁ { state := sState M cfg.state 0, tape := binTape }).tape } := by
      cases h : runDTM (compileSymDTM M) k₁ { state := sState M cfg.state 0, tape := binTape }
      simp only [h] at hs₁' ⊢
      simp [hs₁']
    refine ⟨k₁ + k₂, by omega, ?_, ?_⟩
    · rw [runDTM_add, hcfg]; exact hs₂
    · rw [runDTM_add, hcfg]; exact ht₂

/-! ## Preamble Correctness (`initTape x` → `encodeSymTape (symInitTape x)`) -/

private theorem skipRight_bits (M : SymDTM) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)
    (bs : List Bool) (l : List TapeSymbol) (r : List TapeSymbol) :
    runDTM (compileSymDTM M) bs.length
      { state := pState M k (by unfold preambleSize; omega)
        tape := match bs with
          | [] => { left := l, head := TapeSymbol.blank, right := r }
          | b :: bs' => { left := l, head := TapeSymbol.bit b, right := bs'.map TapeSymbol.bit ++ TapeSymbol.blank :: r } } =
      { state := pState M k (by unfold preambleSize; omega)
        tape := { left := bs.reverse.map TapeSymbol.bit ++ l, head := TapeSymbol.blank, right := r } } := by
  induction bs generalizing l with
  | nil => simp [runDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runDTM_add]
    cases bs with
    | nil =>
      simp only [runDTM]
      rw [step_pState M k (by unfold preambleSize; omega)]
      rcases hk with rfl | rfl | rfl | rfl <;> simp [preambleTrans, moveTape, runDTM]
    | cons b' bs' =>
      have h1 : runDTM (compileSymDTM M) 1
          { state := pState M k (by unfold preambleSize; omega)
            tape := { left := l, head := TapeSymbol.bit b,
                      right := (b' :: bs').map TapeSymbol.bit ++ TapeSymbol.blank :: r } } =
          { state := pState M k (by unfold preambleSize; omega)
            tape := { left := TapeSymbol.bit b :: l, head := TapeSymbol.bit b',
                      right := bs'.map TapeSymbol.bit ++ TapeSymbol.blank :: r } } := by
        simp only [runDTM]
        rw [step_pState M k (by unfold preambleSize; omega)]
        rcases hk with rfl | rfl | rfl | rfl <;> simp [preambleTrans, moveTape]
      rw [h1, ih (TapeSymbol.bit b :: l)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem skipRight_bits_nil (M : SymDTM) (k : Nat) (hk : k = 3 ∨ k = 4)
    (bs : List Bool) (l : List TapeSymbol) :
    runDTM (compileSymDTM M) bs.length
      { state := pState M k (by unfold preambleSize; omega)
        tape := match bs with
          | [] => { left := l, head := TapeSymbol.blank, right := [] }
          | b :: bs' => { left := l, head := TapeSymbol.bit b, right := bs'.map TapeSymbol.bit } } =
      { state := pState M k (by unfold preambleSize; omega)
        tape := { left := bs.reverse.map TapeSymbol.bit ++ l, head := TapeSymbol.blank, right := [] } } := by
  induction bs generalizing l with
  | nil => simp [runDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runDTM_add]
    cases bs with
    | nil =>
      simp only [runDTM]
      rw [step_pState M k (by unfold preambleSize; omega)]
      rcases hk with rfl | rfl <;> simp [preambleTrans, moveTape, runDTM]
    | cons b' bs' =>
      have h1 : runDTM (compileSymDTM M) 1
          { state := pState M k (by unfold preambleSize; omega)
            tape := { left := l, head := TapeSymbol.bit b, right := (b' :: bs').map TapeSymbol.bit } } =
          { state := pState M k (by unfold preambleSize; omega)
            tape := { left := TapeSymbol.bit b :: l, head := TapeSymbol.bit b', right := bs'.map TapeSymbol.bit } } := by
        simp only [runDTM]
        rw [step_pState M k (by unfold preambleSize; omega)]
        rcases hk with rfl | rfl <;> simp [preambleTrans, moveTape]
      rw [h1, ih (TapeSymbol.bit b :: l)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem skipLeft_bits (M : SymDTM) (k : Nat) (hk : k = 9 ∨ k = 12)
    (bs : List Bool) (l : List TapeSymbol) (r : List TapeSymbol) :
    runDTM (compileSymDTM M) bs.length
      { state := pState M k (by unfold preambleSize; omega)
        tape := match bs with
          | [] => { left := l, head := TapeSymbol.blank, right := r }
          | b :: bs' => { left := bs'.map TapeSymbol.bit ++ TapeSymbol.blank :: l, head := TapeSymbol.bit b, right := r } } =
      { state := pState M k (by unfold preambleSize; omega)
        tape := { left := l, head := TapeSymbol.blank, right := bs.reverse.map TapeSymbol.bit ++ r } } := by
  induction bs generalizing r with
  | nil => simp [runDTM]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Nat.add_comm, runDTM_add]
    cases bs with
    | nil =>
      simp only [runDTM]
      rw [step_pState M k (by unfold preambleSize; omega)]
      rcases hk with rfl | rfl <;> simp [preambleTrans, moveTape, runDTM]
    | cons b' bs' =>
      have h1 : runDTM (compileSymDTM M) 1
          { state := pState M k (by unfold preambleSize; omega)
            tape := { left := (b' :: bs').map TapeSymbol.bit ++ TapeSymbol.blank :: l,
                      head := TapeSymbol.bit b, right := r } } =
          { state := pState M k (by unfold preambleSize; omega)
            tape := { left := bs'.map TapeSymbol.bit ++ TapeSymbol.blank :: l,
                      head := TapeSymbol.bit b', right := TapeSymbol.bit b :: r } } := by
        simp only [runDTM]
        rw [step_pState M k (by unfold preambleSize; omega)]
        rcases hk with rfl | rfl <;> simp [preambleTrans, moveTape]
      rw [h1, ih (TapeSymbol.bit b :: r)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- Pure-bit encoding of a bitstring as 3-bit `Sym.b0` / `Sym.b1` blocks. -/
def expandBits : Bitstring → List Bool
  | [] => []
  | false :: bs => false :: false :: true :: expandBits bs
  | true :: bs  => false :: true :: false :: expandBits bs

private theorem expandBits_append (x y : Bitstring) :
    expandBits (x ++ y) = expandBits x ++ expandBits y := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [expandBits, ih]

private theorem expandBits_length (x : Bitstring) :
    (expandBits x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [expandBits, ih] <;> omega

private theorem expandBits_eq_encodeSymList (x : Bitstring) :
    (expandBits x).map TapeSymbol.bit = encodeSymList (x.map bitToSym) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [expandBits, bitToSym, encodeSymList, symToList, symCode, ih]

private theorem expandBits_nonempty_encodeSymTape (b : Bool) (bs : Bitstring) (blanks : Nat) :
    TapeEquiv
      (moveTape { left := List.replicate (blanks + 1) TapeSymbol.blank
                  head := TapeSymbol.blank
                  right := (expandBits (b :: bs)).map TapeSymbol.bit }
        TapeSymbol.blank Move.right)
      (encodeSymTape (symInitTape (b :: bs))) := by
  cases b <;> (
    simp only [expandBits, List.map_cons, moveTape, symInitTape, bitToSym, encodeSymTape,
      encodeSymListRev, symCode, expandBits_eq_encodeSymList]
    refine ⟨rfl, ?_, fun _ => rfl⟩
    intro i
    have hrep : TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank =
        List.replicate (blanks + 2) TapeSymbol.blank := by
      simp [List.replicate_succ]
    rw [hrep]
    exact symAt_blank_replicate (blanks + 2) i)

/-- One full pass of the preamble over a non-empty remaining input `b :: bs`. -/
private theorem preamble_loop (M : SymDTM) (b : Bool) (bs : Bitstring) (out : Bitstring)
    (blanks : Nat) :
    ∃ k ≤ (6 * (out.length + bs.length + 1) + 10) * (bs.length + 1),
      (runDTM (compileSymDTM M) k
        { state := pState M 0
          tape := { left := List.replicate blanks TapeSymbol.blank
                    head := TapeSymbol.bit b
                    right := bs.map TapeSymbol.bit ++ TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } }).state =
        sState M M.start 0 ∧
      TapeEquiv
        (runDTM (compileSymDTM M) k
          { state := pState M 0
            tape := { left := List.replicate blanks TapeSymbol.blank
                      head := TapeSymbol.bit b
                      right := bs.map TapeSymbol.bit ++ TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } }).tape
        (encodeSymTape (symInitTape (out ++ b :: bs))) := by
  induction bs generalizing b out blanks with
  | nil =>
    let k1 : Nat := 1
    let k2 : Nat := 1
    let k3 : Nat := (expandBits out).length
    let k4 : Nat := 3
    let k5 : Nat := (expandBits out).length + 2
    let k6 : Nat := 3
    have htotal : k1 + k2 + k3 + k4 + k5 + k6 ≤ (6 * (out.length + 0 + 1) + 10) * (0 + 1) := by
      dsimp only [k1, k2, k3, k4, k5, k6]
      rw [expandBits_length]
      omega
    have hmid :
        runDTM (compileSymDTM M) (1 + 1 + (expandBits out).length + 3 + ((expandBits out).length + 2))
          { state := pState M 0
            tape := { left := List.replicate blanks TapeSymbol.blank
                      head := TapeSymbol.bit b
                      right := TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
        { state := pState M 9
          tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                    head := TapeSymbol.blank
                    right := (expandBits (out ++ [b])).map TapeSymbol.bit } } := by
      rw [runDTM_add (compileSymDTM M) (1 + 1 + (expandBits out).length + 3) ((expandBits out).length + 2),
          runDTM_add (compileSymDTM M) (1 + 1 + (expandBits out).length) 3,
          runDTM_add (compileSymDTM M) (1 + 1) (expandBits out).length,
          runDTM_add (compileSymDTM M) 1 1]
      cases b with
      | false =>
        have s1 : runDTM (compileSymDTM M) 1
            { state := pState M 0
              tape := { left := List.replicate blanks TapeSymbol.blank
                        head := TapeSymbol.bit false
                        right := TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
            { state := pState M 1
              tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank
                        right := (expandBits out).map TapeSymbol.bit } } := by
          simp only [runDTM]
          rw [step_pState M 0]
          simp [preambleTrans, moveTape, List.replicate_succ]
        rw [s1]
        have s2 : runDTM (compileSymDTM M) 1
            { state := pState M 1
              tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank
                        right := (expandBits out).map TapeSymbol.bit } } =
            { state := pState M 3
              tape := match expandBits out with
                | [] => { left := TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                          head := TapeSymbol.blank, right := [] }
                | e :: es => { left := TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                               head := TapeSymbol.bit e, right := es.map TapeSymbol.bit } } := by
          simp only [runDTM]
          rw [step_pState M 1]
          cases expandBits out <;> simp [preambleTrans, moveTape]
        rw [s2, skipRight_bits_nil M 3 (Or.inl rfl)]
        have s4 : runDTM (compileSymDTM M) 3
            { state := pState M 3
              tape := { left := (expandBits out).reverse.map TapeSymbol.bit ++
                                TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank, right := [] } } =
            { state := pState M 9
              tape := { left := (false :: (expandBits out).reverse).map TapeSymbol.bit ++
                                TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.bit false
                        right := [TapeSymbol.bit true] } } := by
          simp only [runDTM]
          rw [step_pState M 3]; simp only [preambleTrans, moveTape]
          rw [step_pState M 5]; simp only [preambleTrans, moveTape]
          rw [step_pState M 6]; simp only [preambleTrans, moveTape, List.map_cons, List.cons_append]
        rw [s4]
        have hlen5 : (expandBits out).length + 2 = (false :: false :: (expandBits out).reverse).length := by
          simp
        rw [hlen5]
        have s5 := skipLeft_bits M 9 (Or.inl rfl) (false :: false :: (expandBits out).reverse)
          (List.replicate (blanks + 1) TapeSymbol.blank) [TapeSymbol.bit true]
        simp only [List.reverse_cons, List.reverse_reverse, List.append_assoc, List.map_append,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append] at s5 ⊢
        rw [s5]
        simp [expandBits_append, expandBits]
      | true =>
        have s1 : runDTM (compileSymDTM M) 1
            { state := pState M 0
              tape := { left := List.replicate blanks TapeSymbol.blank
                        head := TapeSymbol.bit true
                        right := TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
            { state := pState M 2
              tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank
                        right := (expandBits out).map TapeSymbol.bit } } := by
          simp only [runDTM]
          rw [step_pState M 0]
          simp [preambleTrans, moveTape, List.replicate_succ]
        rw [s1]
        have s2 : runDTM (compileSymDTM M) 1
            { state := pState M 2
              tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank
                        right := (expandBits out).map TapeSymbol.bit } } =
            { state := pState M 4
              tape := match expandBits out with
                | [] => { left := TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                          head := TapeSymbol.blank, right := [] }
                | e :: es => { left := TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                               head := TapeSymbol.bit e, right := es.map TapeSymbol.bit } } := by
          simp only [runDTM]
          rw [step_pState M 2]
          cases expandBits out <;> simp [preambleTrans, moveTape]
        rw [s2, skipRight_bits_nil M 4 (Or.inr rfl)]
        have s4 : runDTM (compileSymDTM M) 3
            { state := pState M 4
              tape := { left := (expandBits out).reverse.map TapeSymbol.bit ++
                                TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank, right := [] } } =
            { state := pState M 9
              tape := { left := (false :: (expandBits out).reverse).map TapeSymbol.bit ++
                                TapeSymbol.blank :: List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.bit true
                        right := [TapeSymbol.bit false] } } := by
          simp only [runDTM]
          rw [step_pState M 4]; simp only [preambleTrans, moveTape]
          rw [step_pState M 7]; simp only [preambleTrans, moveTape]
          rw [step_pState M 8]; simp only [preambleTrans, moveTape, List.map_cons, List.cons_append]
        rw [s4]
        have hlen5 : (expandBits out).length + 2 = (true :: false :: (expandBits out).reverse).length := by
          simp
        rw [hlen5]
        have s5 := skipLeft_bits M 9 (Or.inl rfl) (true :: false :: (expandBits out).reverse)
          (List.replicate (blanks + 1) TapeSymbol.blank) [TapeSymbol.bit false]
        simp only [List.reverse_cons, List.reverse_reverse, List.append_assoc, List.map_append,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append] at s5 ⊢
        rw [s5]
        simp [expandBits_append, expandBits]
    have hfin :
        runDTM (compileSymDTM M) 3
          { state := pState M 9
            tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                      head := TapeSymbol.blank
                      right := (expandBits (out ++ [b])).map TapeSymbol.bit } } =
        { state := sState M M.start 0
          tape := moveTape { left := List.replicate (blanks + 1) TapeSymbol.blank
                             head := TapeSymbol.blank
                             right := (expandBits (out ++ [b])).map TapeSymbol.bit }
                    TapeSymbol.blank Move.right } := by
      simp only [runDTM]
      rw [step_pState M 9]
      simp only [preambleTrans, List.replicate_succ, moveTape]
      rw [step_pState M 10]
      simp only [preambleTrans, moveTape]
      rw [step_pState M 11]
      simp only [preambleTrans, moveTape]
    refine ⟨k1 + k2 + k3 + k4 + k5 + k6, htotal, ?_, ?_⟩
    · dsimp only [k1, k2, k3, k4, k5, k6]
      simp only [List.map_nil, List.nil_append]
      rw [runDTM_add, hmid, hfin]
    · dsimp only [k1, k2, k3, k4, k5, k6]
      simp only [List.map_nil, List.nil_append]
      rw [runDTM_add, hmid, hfin]
      cases hout : out with
      | nil =>
        simpa [hout] using expandBits_nonempty_encodeSymTape b [] blanks
      | cons o os =>
        simpa [hout] using expandBits_nonempty_encodeSymTape o (os ++ [b]) blanks
  | cons b' bs' ih =>
    let kPass : Nat :=
      1 + (b' :: bs').length + 1 + (expandBits out).length + 3 +
      ((expandBits out).length + 2) + 1 + 1 + bs'.length + 1
    have hpass :
        runDTM (compileSymDTM M) kPass
          { state := pState M 0
            tape := { left := List.replicate blanks TapeSymbol.blank
                      head := TapeSymbol.bit b
                      right := (b' :: bs').map TapeSymbol.bit ++
                               TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
        { state := pState M 0
          tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                    head := TapeSymbol.bit b'
                    right := bs'.map TapeSymbol.bit ++
                             TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit } } := by
      dsimp only [kPass]
      have hphase1 :
          runDTM (compileSymDTM M)
            (1 + (b' :: bs').length + 1 + (expandBits out).length + 3 + ((expandBits out).length + 2))
            { state := pState M 0
              tape := { left := List.replicate blanks TapeSymbol.blank
                        head := TapeSymbol.bit b
                        right := (b' :: bs').map TapeSymbol.bit ++
                                 TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
          { state := pState M 9
            tape := { left := (b' :: bs').reverse.map TapeSymbol.bit ++
                              List.replicate (blanks + 1) TapeSymbol.blank
                      head := TapeSymbol.blank
                      right := (expandBits (out ++ [b])).map TapeSymbol.bit } } := by
        rw [runDTM_add (compileSymDTM M) (1 + (b' :: bs').length + 1 + (expandBits out).length + 3) ((expandBits out).length + 2),
            runDTM_add (compileSymDTM M) (1 + (b' :: bs').length + 1 + (expandBits out).length) 3,
            runDTM_add (compileSymDTM M) (1 + (b' :: bs').length + 1) (expandBits out).length,
            runDTM_add (compileSymDTM M) (1 + (b' :: bs').length) 1,
            runDTM_add (compileSymDTM M) 1 (b' :: bs').length]
        cases b with
        | false =>
          have s1 : runDTM (compileSymDTM M) 1
              { state := pState M 0
                tape := { left := List.replicate blanks TapeSymbol.blank
                          head := TapeSymbol.bit false
                          right := (b' :: bs').map TapeSymbol.bit ++
                                   TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
              { state := pState M 1
                tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                          head := TapeSymbol.bit b'
                          right := bs'.map TapeSymbol.bit ++
                                   TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } := by
            simp only [runDTM]
            rw [step_pState M 0]
            simp [preambleTrans, moveTape, List.replicate_succ]
          rw [s1]
          have s2 := skipRight_bits M 1 (Or.inl rfl) (b' :: bs')
            (List.replicate (blanks + 1) TapeSymbol.blank) ((expandBits out).map TapeSymbol.bit)
          rw [s2]
          have s3 : runDTM (compileSymDTM M) 1
              { state := pState M 1
                tape := { left := (b' :: bs').reverse.map TapeSymbol.bit ++
                                  List.replicate (blanks + 1) TapeSymbol.blank
                          head := TapeSymbol.blank
                          right := (expandBits out).map TapeSymbol.bit } } =
              { state := pState M 3
                tape := match expandBits out with
                  | [] => { left := TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                    List.replicate (blanks + 1) TapeSymbol.blank)
                            head := TapeSymbol.blank, right := [] }
                  | e :: es => { left := TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                         List.replicate (blanks + 1) TapeSymbol.blank)
                                 head := TapeSymbol.bit e, right := es.map TapeSymbol.bit } } := by
            simp only [runDTM]
            rw [step_pState M 1]
            cases expandBits out <;> simp [preambleTrans, moveTape]
          rw [s3, skipRight_bits_nil M 3 (Or.inl rfl)]
          have s4 : runDTM (compileSymDTM M) 3
              { state := pState M 3
                tape := { left := (expandBits out).reverse.map TapeSymbol.bit ++
                                  TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                  List.replicate (blanks + 1) TapeSymbol.blank)
                          head := TapeSymbol.blank, right := [] } } =
              { state := pState M 9
                tape := { left := (false :: (expandBits out).reverse).map TapeSymbol.bit ++
                                  TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                  List.replicate (blanks + 1) TapeSymbol.blank)
                          head := TapeSymbol.bit false
                          right := [TapeSymbol.bit true] } } := by
            simp only [runDTM]
            rw [step_pState M 3]; simp only [preambleTrans, moveTape]
            rw [step_pState M 5]; simp only [preambleTrans, moveTape]
            rw [step_pState M 6]; simp only [preambleTrans, moveTape, List.map_cons, List.cons_append]
          rw [s4]
          have hlen5 : (expandBits out).length + 2 = (false :: false :: (expandBits out).reverse).length := by
            simp
          rw [hlen5]
          have s5 := skipLeft_bits M 9 (Or.inl rfl) (false :: false :: (expandBits out).reverse)
            ((b' :: bs').reverse.map TapeSymbol.bit ++ List.replicate (blanks + 1) TapeSymbol.blank)
            [TapeSymbol.bit true]
          simp only [List.reverse_cons, List.reverse_reverse, List.append_assoc, List.map_append,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append] at s5 ⊢
          rw [s5]
          simp [expandBits_append, expandBits]
        | true =>
          have s1 : runDTM (compileSymDTM M) 1
              { state := pState M 0
                tape := { left := List.replicate blanks TapeSymbol.blank
                          head := TapeSymbol.bit true
                          right := (b' :: bs').map TapeSymbol.bit ++
                                   TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } =
              { state := pState M 2
                tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                          head := TapeSymbol.bit b'
                          right := bs'.map TapeSymbol.bit ++
                                   TapeSymbol.blank :: (expandBits out).map TapeSymbol.bit } } := by
            simp only [runDTM]
            rw [step_pState M 0]
            simp [preambleTrans, moveTape, List.replicate_succ]
          rw [s1]
          have s2 := skipRight_bits M 2 (Or.inr (Or.inl rfl)) (b' :: bs')
            (List.replicate (blanks + 1) TapeSymbol.blank) ((expandBits out).map TapeSymbol.bit)
          rw [s2]
          have s3 : runDTM (compileSymDTM M) 1
              { state := pState M 2
                tape := { left := (b' :: bs').reverse.map TapeSymbol.bit ++
                                  List.replicate (blanks + 1) TapeSymbol.blank
                          head := TapeSymbol.blank
                          right := (expandBits out).map TapeSymbol.bit } } =
              { state := pState M 4
                tape := match expandBits out with
                  | [] => { left := TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                    List.replicate (blanks + 1) TapeSymbol.blank)
                            head := TapeSymbol.blank, right := [] }
                  | e :: es => { left := TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                         List.replicate (blanks + 1) TapeSymbol.blank)
                                 head := TapeSymbol.bit e, right := es.map TapeSymbol.bit } } := by
            simp only [runDTM]
            rw [step_pState M 2]
            cases expandBits out <;> simp [preambleTrans, moveTape]
          rw [s3, skipRight_bits_nil M 4 (Or.inr rfl)]
          have s4 : runDTM (compileSymDTM M) 3
              { state := pState M 4
                tape := { left := (expandBits out).reverse.map TapeSymbol.bit ++
                                  TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                  List.replicate (blanks + 1) TapeSymbol.blank)
                          head := TapeSymbol.blank, right := [] } } =
              { state := pState M 9
                tape := { left := (false :: (expandBits out).reverse).map TapeSymbol.bit ++
                                  TapeSymbol.blank :: ((b' :: bs').reverse.map TapeSymbol.bit ++
                                  List.replicate (blanks + 1) TapeSymbol.blank)
                          head := TapeSymbol.bit true
                          right := [TapeSymbol.bit false] } } := by
            simp only [runDTM]
            rw [step_pState M 4]; simp only [preambleTrans, moveTape]
            rw [step_pState M 7]; simp only [preambleTrans, moveTape]
            rw [step_pState M 8]; simp only [preambleTrans, moveTape, List.map_cons, List.cons_append]
          rw [s4]
          have hlen5 : (expandBits out).length + 2 = (true :: false :: (expandBits out).reverse).length := by
            simp
          rw [hlen5]
          have s5 := skipLeft_bits M 9 (Or.inl rfl) (true :: false :: (expandBits out).reverse)
            ((b' :: bs').reverse.map TapeSymbol.bit ++ List.replicate (blanks + 1) TapeSymbol.blank)
            [TapeSymbol.bit false]
          simp only [List.reverse_cons, List.reverse_reverse, List.append_assoc, List.map_append,
            List.map_cons, List.map_nil, List.cons_append, List.nil_append] at s5 ⊢
          rw [s5]
          simp [expandBits_append, expandBits]
      have hphase2 :
          runDTM (compileSymDTM M) (1 + 1 + bs'.length + 1)
            { state := pState M 9
              tape := { left := (b' :: bs').reverse.map TapeSymbol.bit ++
                                List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank
                        right := (expandBits (out ++ [b])).map TapeSymbol.bit } } =
          { state := pState M 0
            tape := { left := List.replicate (blanks + 1) TapeSymbol.blank
                      head := TapeSymbol.bit b'
                      right := bs'.map TapeSymbol.bit ++
                               TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit } } := by
        have hne : (b' :: bs').reverse ≠ [] := by simp
        obtain ⟨lastBit, revInit, hrev⟩ := List.exists_cons_of_ne_nil hne
        have hlen_rev : revInit.length = bs'.length := by
          have := congrArg List.length hrev
          simp at this
          omega
        have hrev_back : revInit.reverse ++ [lastBit] = b' :: bs' := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this.symm
        rw [hrev]
        rw [runDTM_add, runDTM_add, runDTM_add]
        have s6 : runDTM (compileSymDTM M) 1
            { state := pState M 9
              tape := { left := (lastBit :: revInit).map TapeSymbol.bit ++
                                List.replicate (blanks + 1) TapeSymbol.blank
                        head := TapeSymbol.blank
                        right := (expandBits (out ++ [b])).map TapeSymbol.bit } } =
            { state := pState M 10
              tape := { left := revInit.map TapeSymbol.bit ++
                                TapeSymbol.blank :: List.replicate blanks TapeSymbol.blank
                        head := TapeSymbol.bit lastBit
                        right := TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit } } := by
          simp only [runDTM]
          rw [step_pState M 9]
          simp [preambleTrans, moveTape, List.replicate_succ]
        rw [s6]
        have s7 : runDTM (compileSymDTM M) 1
            { state := pState M 10
              tape := { left := revInit.map TapeSymbol.bit ++
                                TapeSymbol.blank :: List.replicate blanks TapeSymbol.blank
                        head := TapeSymbol.bit lastBit
                        right := TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit } } =
            { state := pState M 12
              tape := match revInit with
                | [] => { left := List.replicate blanks TapeSymbol.blank
                          head := TapeSymbol.blank
                          right := TapeSymbol.bit lastBit :: TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit }
                | r0 :: rs0 => { left := rs0.map TapeSymbol.bit ++ TapeSymbol.blank :: List.replicate blanks TapeSymbol.blank
                                 head := TapeSymbol.bit r0
                                 right := TapeSymbol.bit lastBit :: TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit } } := by
          simp only [runDTM]
          rw [step_pState M 10]
          cases revInit <;> simp [preambleTrans, moveTape]
        rw [s7, ← hlen_rev, skipLeft_bits M 12 (Or.inr rfl)]
        have hright_eq :
            revInit.reverse.map TapeSymbol.bit ++
              TapeSymbol.bit lastBit :: TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit =
            TapeSymbol.bit b' :: (bs'.map TapeSymbol.bit ++ TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit) := by
          have hmap := congrArg (List.map TapeSymbol.bit) hrev_back
          simp only [List.map_append, List.map_cons, List.map_nil] at hmap
          calc revInit.reverse.map TapeSymbol.bit ++
                TapeSymbol.bit lastBit :: TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit
              = (revInit.reverse.map TapeSymbol.bit ++ [TapeSymbol.bit lastBit]) ++
                (TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit) := by
                  simp [List.append_assoc]
            _ = (TapeSymbol.bit b' :: bs'.map TapeSymbol.bit) ++
                (TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit) := by
                  rw [hmap]
            _ = TapeSymbol.bit b' :: (bs'.map TapeSymbol.bit ++
                TapeSymbol.blank :: (expandBits (out ++ [b])).map TapeSymbol.bit) := rfl
        rw [hright_eq]
        simp only [runDTM]
        rw [step_pState M 12]
        simp [preambleTrans, moveTape, List.replicate_succ]
      have hassoc :
          1 + (b' :: bs').length + 1 + (expandBits out).length + 3 + ((expandBits out).length + 2) +
            1 + 1 + bs'.length + 1 =
          (1 + (b' :: bs').length + 1 + (expandBits out).length + 3 + ((expandBits out).length + 2)) +
            (1 + 1 + bs'.length + 1) := by omega
      rw [hassoc, runDTM_add, hphase1, hphase2]
    rcases ih b' (out ++ [b]) (blanks + 1) with ⟨kRest, hkRest, hsRest, htRest⟩
    have hN : (out ++ [b]).length + bs'.length + 1 = out.length + (b' :: bs').length + 1 := by
      simp; omega
    have hkPass_le : kPass ≤ 6 * (out.length + (b' :: bs').length + 1) + 10 := by
      dsimp only [kPass]
      rw [expandBits_length]
      simp only [List.length_cons]
      omega
    have hkTotal : kPass + kRest ≤
        (6 * (out.length + (b' :: bs').length + 1) + 10) * ((b' :: bs').length + 1) := by
      rw [hN] at hkRest
      simp only [List.length_cons] at hkRest hkPass_le ⊢
      have hmul : (6 * (out.length + (bs'.length + 1) + 1) + 10) * (bs'.length + 1 + 1) =
          (6 * (out.length + (bs'.length + 1) + 1) + 10) +
          (6 * (out.length + (bs'.length + 1) + 1) + 10) * (bs'.length + 1) := by
        rw [Nat.mul_succ]; omega
      omega
    refine ⟨kPass + kRest, hkTotal, ?_, ?_⟩
    · rw [runDTM_add, hpass]; exact hsRest
    · rw [runDTM_add, hpass]
      simpa [List.append_assoc] using htRest

/-- The 13-state preamble converts `initTape x` into `encodeSymTape (symInitTape x)`
up to `TapeEquiv` in at most `16 * (x.length ^ 2 + 1)` steps. -/
theorem preamble_reaches_start (M : SymDTM) (x : Bitstring) :
    ∃ k ≤ 16 * (x.length ^ 2 + 1),
      (runDTM (compileSymDTM M) k (initConfig (compileSymDTM M) x)).state =
        sState M M.start 0 ∧
      TapeEquiv
        (runDTM (compileSymDTM M) k (initConfig (compileSymDTM M) x)).tape
        (encodeSymTape (symInitTape x)) := by
  cases x with
  | nil =>
    refine ⟨1, by decide, ?_, ?_⟩
    · change (stepConfig (compileSymDTM M) { state := pState M 0, tape := initTape [] }).state = sState M M.start 0
      rw [step_pState M 0]
      simp [preambleTrans, initTape]
      rfl
    · change TapeEquiv (stepConfig (compileSymDTM M) { state := pState M 0, tape := initTape [] }).tape
        (encodeSymTape (symInitTape []))
      rw [step_pState M 0]
      simp only [initTape, preambleTrans, moveTape, symInitTape, encodeSymTape, encodeSymListRev,
        encodeSymList, symCode]
      exact ⟨rfl, fun _ => rfl, fun i => (symAt_two_blanks i).symm⟩
  | cons b bs =>
    rcases preamble_loop M b bs [] 0 with ⟨k, hk, hst, hteq⟩
    have hinit : TapeEquiv (initTape (b :: bs))
        { left := List.replicate 0 TapeSymbol.blank
          head := TapeSymbol.bit b
          right := bs.map TapeSymbol.bit ++ TapeSymbol.blank :: (expandBits []).map TapeSymbol.bit } := by
      simp only [initTape, List.replicate_zero, expandBits, List.map_nil]
      refine ⟨rfl, fun _ => rfl, ?_⟩
      intro i
      have := symAt_append_blanks (bs.map TapeSymbol.bit) 1 i
      simpa [List.replicate] using this.symm
    have htr := runDTM_tapeEquiv (compileSymDTM M) k
      (initConfig (compileSymDTM M) (b :: bs))
      { state := pState M 0
        tape := { left := List.replicate 0 TapeSymbol.blank
                  head := TapeSymbol.bit b
                  right := bs.map TapeSymbol.bit ++ TapeSymbol.blank :: (expandBits []).map TapeSymbol.bit } }
      rfl hinit
    have hk_bound : k ≤ 16 * ((b :: bs).length ^ 2 + 1) := by
      simp only [List.length_nil, Nat.zero_add, List.length_cons] at hk ⊢
      have hsq : (bs.length + 1) * (bs.length + 1) = (bs.length + 1) ^ 2 := by
        simp [Nat.pow_succ]
      have h1 : (6 * (bs.length + 1) + 10) * (bs.length + 1) =
          6 * ((bs.length + 1) * (bs.length + 1)) + 10 * (bs.length + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have hlin : bs.length + 1 ≤ (bs.length + 1) * (bs.length + 1) := by
        have := Nat.mul_le_mul_left (bs.length + 1) (show 1 ≤ bs.length + 1 by omega)
        simpa [Nat.mul_one] using this
      omega
    refine ⟨k, hk_bound, htr.1.trans hst, tapeEquiv_trans htr.2 (by simpa using hteq)⟩

/-! ## Polynomial-Time Transfer Theorems (`SymDTM` → `InP` / `InNP`) -/

/-- Exact end-to-end simulation of a halting `SymDTM` run on `compileSymDTM M`. -/
theorem compileSymDTM_halted_equiv (M : SymDTM) (t : Nat) (x : Bitstring)
    (hHalt : symHaltsIn M t x = true) :
    (runDTM (compileSymDTM M) (16 * (x.length ^ 2 + 1) + 7 * t)
      (initConfig (compileSymDTM M) x)).state =
      sState M (runSymDTM M t (symInitConfig M x)).state 0 := by
  rcases preamble_reaches_start M x with ⟨k₁, hk₁, hs₁, ht₁⟩
  rcases simulate_steps M t (symInitConfig M x)
      (runDTM (compileSymDTM M) k₁ (initConfig (compileSymDTM M) x)).tape ht₁
    with ⟨k₂, hk₂, hs₂, _⟩
  have hMhalt :
      (runSymDTM M t (symInitConfig M x)).state = M.accept ∨
      (runSymDTM M t (symInitConfig M x)).state = M.reject := by
    unfold symHaltsIn at hHalt
    simpa [Bool.or_eq_true, beq_iff_eq] using hHalt
  have hCfg1 :
      runDTM (compileSymDTM M) k₁ (initConfig (compileSymDTM M) x) =
      { state := sState M M.start 0
        tape := (runDTM (compileSymDTM M) k₁ (initConfig (compileSymDTM M) x)).tape } := by
    cases h : runDTM (compileSymDTM M) k₁ (initConfig (compileSymDTM M) x)
    simp only [h] at hs₁ ⊢
    simp [hs₁]
  have hRun12 :
      (runDTM (compileSymDTM M) (k₁ + k₂) (initConfig (compileSymDTM M) x)).state =
        sState M (runSymDTM M t (symInitConfig M x)).state 0 := by
    rw [runDTM_add, hCfg1]
    exact hs₂
  have hChalt :
      (runDTM (compileSymDTM M) (k₁ + k₂) (initConfig (compileSymDTM M) x)).state =
        (compileSymDTM M).accept ∨
      (runDTM (compileSymDTM M) (k₁ + k₂) (initConfig (compileSymDTM M) x)).state =
        (compileSymDTM M).reject := by
    rw [hRun12]
    rcases hMhalt with hA | hR
    · left; rw [hA]; rfl
    · right; rw [hR]; rfl
  have hsplit : 16 * (x.length ^ 2 + 1) + 7 * t =
      (k₁ + k₂) + ((16 * (x.length ^ 2 + 1) + 7 * t) - (k₁ + k₂)) := by omega
  rw [hsplit, runDTM_add, runDTM_halted (compileSymDTM M) _ _ hChalt]
  exact hRun12

/-- Any language decided by an 8-symbol `SymDTM` in polynomial time is in `InP`. -/
theorem symDTM_inP {L : DecisionLanguage} (M : SymDTM) (T : Nat → Nat)
    (hPoly : PolyBound T) (hDec : SymDecidesInTime M T L) : InP L := by
  let T' : Nat → Nat := fun n => 16 * (n ^ 2 + 1) + 7 * T n
  have hPoly' : PolyBound T' :=
    polyBound_add ⟨16, 2, fun _ => Nat.le_refl _⟩ (polyBound_mul (polyBound_const 7) hPoly)
  refine ⟨compileSymDTM M, T', hPoly', ?_⟩
  intro x
  have hHalt := (hDec x).1
  have hEq := compileSymDTM_halted_equiv M (T x.length) x hHalt
  have hMhalt :
      (runSymDTM M (T x.length) (symInitConfig M x)).state = M.accept ∨
      (runSymDTM M (T x.length) (symInitConfig M x)).state = M.reject := by
    unfold symHaltsIn at hHalt
    simpa [Bool.or_eq_true, beq_iff_eq] using hHalt
  constructor
  · unfold haltsIn
    dsimp only [T']
    rw [hEq]
    rcases hMhalt with hA | hR
    · rw [hA]
      exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr rfl))
    · rw [hR]
      exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr rfl))
  · rw [(hDec x).2]
    unfold symAcceptsIn acceptsIn
    dsimp only [T']
    rw [hEq]
    constructor
    · intro h
      have hA : (runSymDTM M (T x.length) (symInitConfig M x)).state = M.accept := beq_iff_eq.mp h
      rw [hA]
      exact beq_iff_eq.mpr rfl
    · intro h
      change (sState M (runSymDTM M (T x.length) (symInitConfig M x)).state 0 == sState M M.accept 0) = true at h
      exact beq_iff_eq.mpr (sState_inj M (beq_iff_eq.mp h))

/-- Any language verified by an 8-symbol `SymDTM` in polynomial time with polynomial
witness length is in `InNP`. -/
theorem symDTM_inNP {L : DecisionLanguage} (V : SymDTM) (T p : Nat → Nat)
    (hPolyT : PolyBound T) (hPolyP : PolyBound p)
    (hHalt : ∀ x w : Bitstring, symHaltsIn V (T (encodePair x w).length) (encodePair x w) = true)
    (hVer : ∀ x : Bitstring,
      L x ↔ ∃ w : Bitstring,
        w.length ≤ p x.length ∧
        symAcceptsIn V (T (encodePair x w).length) (encodePair x w) = true) :
    InNP L := by
  let T' : Nat → Nat := fun n => 16 * (n ^ 2 + 1) + 7 * T n
  have hPolyT' : PolyBound T' :=
    polyBound_add ⟨16, 2, fun _ => Nat.le_refl _⟩ (polyBound_mul (polyBound_const 7) hPolyT)
  refine ⟨compileSymDTM V, T', p, hPolyT', hPolyP, ?_, ?_⟩
  · intro x w
    have hH := hHalt x w
    have hEq := compileSymDTM_halted_equiv V (T (encodePair x w).length) (encodePair x w) hH
    have hVhalt :
        (runSymDTM V (T (encodePair x w).length) (symInitConfig V (encodePair x w))).state = V.accept ∨
        (runSymDTM V (T (encodePair x w).length) (symInitConfig V (encodePair x w))).state = V.reject := by
      unfold symHaltsIn at hH
      simpa [Bool.or_eq_true, beq_iff_eq] using hH
    unfold haltsIn
    dsimp only [T']
    rw [hEq]
    rcases hVhalt with hA | hR
    · rw [hA]
      exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr rfl))
    · rw [hR]
      exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr rfl))
  · intro x
    rw [hVer x]
    constructor
    · rintro ⟨w, hwlen, hAcc⟩
      refine ⟨w, hwlen, ?_⟩
      unfold acceptsIn
      dsimp only [T']
      rw [compileSymDTM_halted_equiv V (T (encodePair x w).length) (encodePair x w) (hHalt x w)]
      have hA : (runSymDTM V (T (encodePair x w).length) (symInitConfig V (encodePair x w))).state = V.accept :=
        beq_iff_eq.mp hAcc
      rw [hA]
      exact beq_iff_eq.mpr rfl
    · rintro ⟨w, hwlen, hAcc⟩
      refine ⟨w, hwlen, ?_⟩
      unfold acceptsIn at hAcc
      dsimp only [T'] at hAcc
      rw [compileSymDTM_halted_equiv V (T (encodePair x w).length) (encodePair x w) (hHalt x w)] at hAcc
      change (sState V (runSymDTM V (T (encodePair x w).length) (symInitConfig V (encodePair x w))).state 0 == sState V V.accept 0) = true at hAcc
      exact beq_iff_eq.mpr (sState_inj V (beq_iff_eq.mp hAcc))

end Theory.Ground.SymDTM
