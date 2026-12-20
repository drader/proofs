import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions
import Theory.Ground.SAT

/-!
# Ground Theory — Cook–Levin Computation Tableau & Semantic Reduction to 3-SAT

Formalizes the core combinatorial heart of the Cook–Levin theorem:
1. Shifted tape-index semantics (`zipperCell`, `runWithPos`) connecting the
   zipper-tape `Core.Defs.DTM` to finite space-time tableaus of width `2 * S + 1`.
2. Explicit propositional CNF encoding `tableauCNF V S P x` of a `DTM` verifier
   `V` accepting `encodePair x w` within `S` steps for some witness `w` of length `≤ P`.
3. `tableau3CNF V S P x := to3CNF (tableauCNF V S P x)` (`Is3CNF`).
4. Complete equisatisfiability proof (`tableau3CNF_equisat`) and the Semantic
   Cook–Levin Theorem (`cook_levin_semantic`) for every language `L ∈ NP`.
-/

namespace Theory.Ground.CookLevinTableau

open Core.Defs
open Theory.Ground.Basic
open Theory.Ground.PSubsetNP
open Theory.Ground.Reductions
open Theory.Ground.SAT

/-! ## Tape Symbol Indexing & Effective Step Transition -/

/-- Canonical index of a 3-symbol `TapeSymbol` in `{0, 1, 2}`. -/
def symIdx : TapeSymbol → Nat
  | .blank => 0
  | .bit false => 1
  | .bit true => 2

/-- Exhaustive list of the 3 tape symbols. -/
def allSyms : List TapeSymbol :=
  [.blank, .bit false, .bit true]

theorem symIdx_lt (s : TapeSymbol) : symIdx s < 3 := by
  cases s with
  | blank => decide
  | bit b => cases b <;> decide

theorem symIdx_inj {s₁ s₂ : TapeSymbol} (h : symIdx s₁ = symIdx s₂) : s₁ = s₂ := by
  cases s₁ with
  | blank =>
    cases s₂ with
    | blank => rfl
    | bit b => cases b <;> simp [symIdx] at h
  | bit b₁ =>
    cases s₂ with
    | blank => cases b₁ <;> simp [symIdx] at h
    | bit b₂ => cases b₁ <;> cases b₂ <;> simp [symIdx] at h <;> rfl

theorem mem_allSyms (s : TapeSymbol) : s ∈ allSyms := by
  cases s with
  | blank => simp [allSyms]
  | bit b => cases b <;> simp [allSyms]

/-- Effective 1-step transition of `V`, treating `accept` and `reject` as absorbing. -/
def effTrans (V : DTM) (q : Fin V.numStates) (s : TapeSymbol) :
    Fin V.numStates × TapeSymbol × Move :=
  if q = V.accept ∨ q = V.reject then (q, s, .stay) else V.transition q s

theorem stepConfig_eq_effTrans (V : DTM) (cfg : Config V) :
    stepConfig V cfg =
      let (q', w, d) := effTrans V cfg.state cfg.tape.head
      { state := q', tape := moveTape cfg.tape w d } := by
  unfold stepConfig effTrans
  split
  · rfl
  · rfl

/-! ## Indexed Tape Semantics (`zipperCell` & `runWithPos`) -/

/-- Symbol at absolute column `j` on zipper tape `t` when the head is at column `h`. -/
def zipperCell (t : Tape) (h j : Nat) : TapeSymbol :=
  if j = h then t.head
  else if j < h then symAt t.left (h - 1 - j)
  else symAt t.right (j - h - 1)

/-- Updated head column after a `Move`. -/
def movePos (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

theorem zipperCell_moveTape (t : Tape) (w : TapeSymbol) (m : Move) (h j : Nat)
    (hpos : m = .left → 0 < h) :
    zipperCell (moveTape t w m) (movePos h m) j =
      if j = h then w else zipperCell t h j := by
  cases m with
  | stay =>
    unfold moveTape movePos zipperCell
    by_cases h1 : j = h
    · simp [h1]
    · by_cases h2 : j < h <;> simp [h1, h2]
  | right =>
    unfold moveTape movePos zipperCell
    cases hr : t.right with
    | nil =>
      by_cases h1 : j = h
      · subst h1
        have hne : j ≠ j + 1 := by omega
        have hlt : j < j + 1 := by omega
        have hsub : j + 1 - 1 - j = 0 := by omega
        simp [hne, hlt, hsub, symAt]
      · by_cases h2 : j < h
        · have hne : j ≠ h + 1 := by omega
          have hlt : j < h + 1 := by omega
          have hsub : h - j = (h - 1 - j) + 1 := by omega
          simp [h1, h2, hne, hlt, hsub, symAt]
        · by_cases h3 : j = h + 1
          · subst h3
            simp [h1, h2, symAt]
          · have hlt : ¬ j < h + 1 := by omega
            simp [h1, h2, h3, hlt, symAt]
    | cons r rs =>
      by_cases h1 : j = h
      · subst h1
        have hne : j ≠ j + 1 := by omega
        have hlt : j < j + 1 := by omega
        have hsub : j + 1 - 1 - j = 0 := by omega
        simp [hne, hlt, hsub, symAt]
      · by_cases h2 : j < h
        · have hne : j ≠ h + 1 := by omega
          have hlt : j < h + 1 := by omega
          have hsub : h - j = (h - 1 - j) + 1 := by omega
          simp [h1, h2, hne, hlt, hsub, symAt]
        · by_cases h3 : j = h + 1
          · subst h3
            have hsub : h + 1 - h - 1 = 0 := by omega
            simp [h1, h2, hsub, symAt]
          · have hlt : ¬ j < h + 1 := by omega
            have hsub : j - h - 1 = (j - (h + 1) - 1) + 1 := by omega
            simp [h1, h2, h3, hlt, hsub, symAt]
  | left =>
    have hgt : 0 < h := hpos rfl
    unfold moveTape movePos zipperCell
    cases hl : t.left with
    | nil =>
      by_cases h1 : j = h
      · subst h1
        have hne : j ≠ j - 1 := by omega
        have hlt : ¬ j < j - 1 := by omega
        have hsub : j - (j - 1) - 1 = 0 := by omega
        simp [hne, hlt, hsub, symAt]
      · by_cases h2 : j < h
        · by_cases h3 : j = h - 1
          · subst h3
            simp [h1, h2, symAt]
          · have hlt : j < h - 1 := by omega
            simp [h1, h2, h3, hlt, symAt]
        · have hne : j ≠ h - 1 := by omega
          have hlt : ¬ j < h - 1 := by omega
          have hsub : j - (h - 1) - 1 = (j - h - 1) + 1 := by omega
          simp [h1, h2, hne, hlt, hsub, symAt]
    | cons l ls =>
      by_cases h1 : j = h
      · subst h1
        have hne : j ≠ j - 1 := by omega
        have hlt : ¬ j < j - 1 := by omega
        have hsub : j - (j - 1) - 1 = 0 := by omega
        simp [hne, hlt, hsub, symAt]
      · by_cases h2 : j < h
        · by_cases h3 : j = h - 1
          · subst h3
            have hsub : h - 1 - (h - 1) = 0 := by omega
            simp [h1, h2, hsub, symAt]
          · have hlt : j < h - 1 := by omega
            have hsub : h - 1 - j = (h - 1 - 1 - j) + 1 := by omega
            simp [h1, h2, h3, hlt, hsub, symAt]
        · have hne : j ≠ h - 1 := by omega
          have hlt : ¬ j < h - 1 := by omega
          have hsub : j - (h - 1) - 1 = (j - h - 1) + 1 := by omega
          simp [h1, h2, hne, hlt, hsub, symAt]

/-- Run `V` for `t` steps from `(cfg0, h0)`, tracking the absolute head column. -/
def runWithPos (V : DTM) (cfg0 : Config V) (h0 : Nat) : Nat → Config V × Nat
  | 0 => (cfg0, h0)
  | t + 1 =>
    let (cfg, h) := runWithPos V cfg0 h0 t
    let (_, _, dir) := effTrans V cfg.state cfg.tape.head
    (stepConfig V cfg, movePos h dir)

theorem runWithPos_fst (V : DTM) (cfg0 : Config V) (h0 : Nat) :
    ∀ t : Nat, (runWithPos V cfg0 h0 t).1 = runDTM V t cfg0
  | 0 => rfl
  | t + 1 => by
    simp only [runWithPos]
    rw [runWithPos_fst V cfg0 h0 t]
    have hadd := runDTM_add V t 1 cfg0
    simpa [runDTM] using hadd.symm

theorem runWithPos_bounds (V : DTM) (cfg0 : Config V) (S : Nat) :
    ∀ t : Nat, t ≤ S →
      S - t ≤ (runWithPos V cfg0 S t).2 ∧ (runWithPos V cfg0 S t).2 ≤ S + t
  | 0, _ => by simp [runWithPos]
  | t + 1, ht => by
    have ih := runWithPos_bounds V cfg0 S t (by omega)
    simp only [runWithPos]
    cases (effTrans V (runWithPos V cfg0 S t).1.state (runWithPos V cfg0 S t).1.tape.head).2.2 <;>
      simp only [movePos] <;> omega

/-- Symbol of `initTape y` at offset `k` from the initial head position. -/
def bitstringSymAt (y : Bitstring) (k : Nat) : TapeSymbol :=
  match y[k]? with
  | none => .blank
  | some b => .bit b

theorem symAt_map_bit :
    ∀ (bs : Bitstring) (k : Nat), symAt (bs.map TapeSymbol.bit) k = bitstringSymAt bs k
  | [], _ => by simp [symAt, bitstringSymAt]
  | b :: bs, 0 => by simp [symAt, bitstringSymAt]
  | b :: bs, k + 1 => by simpa [symAt, bitstringSymAt] using symAt_map_bit bs k

theorem zipperCell_initTape (y : Bitstring) (S j : Nat) :
    zipperCell (initTape y) S j =
      if j < S then .blank else bitstringSymAt y (j - S) := by
  unfold zipperCell
  by_cases hlt : j < S
  · have hne : j ≠ S := by omega
    cases y <;> simp [hlt, hne, initTape, symAt]
  · by_cases heq : j = S
    · subst heq
      cases y <;> simp [initTape, bitstringSymAt]
    · have hgt : S < j := by omega
      cases y with
      | nil => simp [hlt, heq, initTape, symAt, bitstringSymAt]
      | cons b bs =>
        simp only [hlt, heq, ↓reduceIte, initTape, symAt_map_bit]
        have hsub : j - S = (j - S - 1) + 1 := by omega
        rw [hsub]
        rfl

/-- Prefix portion of `encodePair x w`: doubled bits of `x` followed by `[false, true]`. -/
def pairPrefix (x : Bitstring) : Bitstring :=
  (x.flatMap fun b => [b, b]) ++ [false, true]

theorem encodePair_eq_prefix_append (x w : Bitstring) :
    encodePair x w = pairPrefix x ++ w := rfl

theorem pairPrefix_length (x : Bitstring) :
    (pairPrefix x).length = 2 * x.length + 2 := by
  unfold pairPrefix
  induction x with
  | nil => simp
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

/-! ## Tableau Variable Indexing & Canonical Assignment -/

/-- Number of tape columns tracked in an `S`-step tableau: `2 * S + 1`. -/
def tblWidth (S : Nat) : Nat :=
  2 * S + 1

/-- Number of propositional variables allocated per time slice `t`. -/
def tblStride (S Q : Nat) : Nat :=
  4 * tblWidth S + Q

/-- Propositional variable: at step `t`, column `j` holds symbol `s`. -/
def cellVar (S Q t j : Nat) (s : TapeSymbol) : Nat :=
  t * tblStride S Q + 3 * j + symIdx s

/-- Propositional variable: at step `t`, the tape head is at column `j`. -/
def headVar (S Q t j : Nat) : Nat :=
  t * tblStride S Q + 3 * tblWidth S + j

/-- Propositional variable: at step `t`, the control state is `q`. -/
def stateVar (S Q t q : Nat) : Nat :=
  t * tblStride S Q + 4 * tblWidth S + q

/-- Positive literal for variable `v`. -/
def posLit (v : Nat) : Literal := ⟨v, false⟩

/-- Negative literal for variable `v`. -/
def negLit (v : Nat) : Literal := ⟨v, true⟩

/-- Canonical truth assignment induced by running `V` on `encodePair x w`. -/
def tableauAssign (V : DTM) (S : Nat) (x w : Bitstring) : Assignment := fun v =>
  let W := tblWidth S
  let str := tblStride S V.numStates
  if str = 0 then false
  else
    let t := v / str
    let r := v % str
    let (cfg, h) := runWithPos V (initConfig V (encodePair x w)) S t
    if r < 3 * W then
      decide (symIdx (zipperCell cfg.tape h (r / 3)) = r % 3)
    else if r < 4 * W then
      decide (h = r - 3 * W)
    else
      decide (cfg.state.val = r - 4 * W)

private theorem div_mod_stride (t r str : Nat) (hr : r < str) :
    (t * str + r) / str = t ∧ (t * str + r) % str = r := by
  have hpos : 0 < str := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem tableauAssign_cellVar (V : DTM) (S : Nat) (x w : Bitstring)
    (t j : Nat) (s : TapeSymbol) (hj : j < tblWidth S) :
    tableauAssign V S x w (cellVar S V.numStates t j s) =
      decide (zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
        (runWithPos V (initConfig V (encodePair x w)) S t).2 j = s) := by
  have hs : symIdx s < 3 := symIdx_lt s
  have hr : 3 * j + symIdx s < tblStride S V.numStates := by
    unfold tblStride tblWidth at *; omega
  have hstr : tblStride S V.numStates ≠ 0 := by unfold tblStride tblWidth; omega
  have hdm := div_mod_stride t (3 * j + symIdx s) (tblStride S V.numStates) hr
  have hcv : cellVar S V.numStates t j s = t * tblStride S V.numStates + (3 * j + symIdx s) := by
    unfold cellVar; omega
  unfold tableauAssign
  simp only [hstr, ↓reduceIte, hcv, hdm.1, hdm.2]
  have hlt3W : 3 * j + symIdx s < 3 * tblWidth S := by omega
  simp only [hlt3W, ↓reduceIte]
  have hdiv3 : (3 * j + symIdx s) / 3 = j := by
    rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hs, Nat.add_zero]
  have hmod3 : (3 * j + symIdx s) % 3 = symIdx s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [hdiv3, hmod3]
  by_cases h : zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
      (runWithPos V (initConfig V (encodePair x w)) S t).2 j = s
  · simp [h]
  · have hne : symIdx (zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
        (runWithPos V (initConfig V (encodePair x w)) S t).2 j) ≠ symIdx s :=
      fun heq => h (symIdx_inj heq)
    simp [h, hne]

theorem tableauAssign_headVar (V : DTM) (S : Nat) (x w : Bitstring)
    (t j : Nat) (hj : j < tblWidth S) :
    tableauAssign V S x w (headVar S V.numStates t j) =
      decide ((runWithPos V (initConfig V (encodePair x w)) S t).2 = j) := by
  have hr : 3 * tblWidth S + j < tblStride S V.numStates := by
    unfold tblStride tblWidth at *; omega
  have hstr : tblStride S V.numStates ≠ 0 := by unfold tblStride tblWidth; omega
  have hdm := div_mod_stride t (3 * tblWidth S + j) (tblStride S V.numStates) hr
  have hhv : headVar S V.numStates t j = t * tblStride S V.numStates + (3 * tblWidth S + j) := by
    unfold headVar; omega
  unfold tableauAssign
  simp only [hstr, ↓reduceIte, hhv, hdm.1, hdm.2]
  have hge3W : ¬ (3 * tblWidth S + j < 3 * tblWidth S) := by omega
  have hlt4W : 3 * tblWidth S + j < 4 * tblWidth S := by omega
  have hsub : 3 * tblWidth S + j - 3 * tblWidth S = j := by omega
  simp [hge3W, hlt4W, hsub]

theorem tableauAssign_stateVar (V : DTM) (S : Nat) (x w : Bitstring)
    (t q : Nat) (hq : q < V.numStates) :
    tableauAssign V S x w (stateVar S V.numStates t q) =
      decide ((runWithPos V (initConfig V (encodePair x w)) S t).1.state.val = q) := by
  have hr : 4 * tblWidth S + q < tblStride S V.numStates := by
    unfold tblStride tblWidth at *; omega
  have hstr : tblStride S V.numStates ≠ 0 := by unfold tblStride tblWidth; omega
  have hdm := div_mod_stride t (4 * tblWidth S + q) (tblStride S V.numStates) hr
  have hsv : stateVar S V.numStates t q = t * tblStride S V.numStates + (4 * tblWidth S + q) := by
    unfold stateVar; omega
  unfold tableauAssign
  simp only [hstr, ↓reduceIte, hsv, hdm.1, hdm.2]
  have hge3W : ¬ (4 * tblWidth S + q < 3 * tblWidth S) := by omega
  have hge4W : ¬ (4 * tblWidth S + q < 4 * tblWidth S) := by omega
  have hsub : 4 * tblWidth S + q - 4 * tblWidth S = q := by omega
  simp [hge3W, hge4W, hsub]

/-! ## Tableau CNF Construction -/

/-- Witness-cell constraints at `t = 0` for column `j`: exactly one symbol in `{blank, 0, 1}`,
plus blank monotonicity (`blank` at `j` implies `blank` at `j + 1`) within the witness region. -/
def witnessCellClauses (S Q j : Nat) (hasNext : Bool) : CNF :=
  [ [posLit (cellVar S Q 0 j .blank),
     posLit (cellVar S Q 0 j (.bit false)),
     posLit (cellVar S Q 0 j (.bit true))],
    [negLit (cellVar S Q 0 j .blank), negLit (cellVar S Q 0 j (.bit false))],
    [negLit (cellVar S Q 0 j .blank), negLit (cellVar S Q 0 j (.bit true))],
    [negLit (cellVar S Q 0 j (.bit false)), negLit (cellVar S Q 0 j (.bit true))] ] ++
  if hasNext then
    [[negLit (cellVar S Q 0 j .blank), posLit (cellVar S Q 0 (j + 1) .blank)]]
  else []

/-- Initial configuration (`t = 0`) clauses for input `x` and witness budget `P`. -/
def initClauses (V : DTM) (S P : Nat) (x : Bitstring) : CNF :=
  let Q := V.numStates
  let W := tblWidth S
  let pref := pairPrefix x
  [ [posLit (stateVar S Q 0 V.start.val)],
    [posLit (headVar S Q 0 S)] ] ++
  (List.range W).flatMap fun j =>
    if j < S then
      [[posLit (cellVar S Q 0 j .blank)]]
    else if j < S + pref.length then
      [[posLit (cellVar S Q 0 j (.bit (pref.getD (j - S) false)))]]
    else if j < S + pref.length + P then
      witnessCellClauses S Q j (decide (j + 1 < S + pref.length + P))
    else
      [[posLit (cellVar S Q 0 j .blank)]]

/-- At-most-one head position at each step `t < S`. -/
def headUniqueClauses (V : DTM) (S : Nat) : CNF :=
  let Q := V.numStates
  let W := tblWidth S
  (List.range S).flatMap fun t =>
    (List.range W).flatMap fun j₁ =>
      (List.range W).flatMap fun j₂ =>
        if j₁ ≠ j₂ then
          [[negLit (headVar S Q t j₁), negLit (headVar S Q t j₂)]]
        else []

/-- Frame axioms: non-head tape cells persist unchanged from step `t` to `t + 1`. -/
def frameClauses (V : DTM) (S : Nat) : CNF :=
  let Q := V.numStates
  let W := tblWidth S
  (List.range S).flatMap fun t =>
    (List.range W).flatMap fun j =>
      allSyms.map fun s =>
        [posLit (headVar S Q t j),
         negLit (cellVar S Q t j s),
         posLit (cellVar S Q (t + 1) j s)]

/-- Head-transition clauses: when the head is at interior column `j` in state `q` reading `s`,
the next state, written symbol, and head position follow `effTrans V q s`. -/
def transClauses (V : DTM) (S : Nat) : CNF :=
  let Q := V.numStates
  let W := tblWidth S
  (List.range S).flatMap fun t =>
    (List.range W).flatMap fun j =>
      if 0 < j ∧ j < 2 * S then
        (List.finRange V.numStates).flatMap fun q =>
          allSyms.flatMap fun s =>
            let (q', ws, d) := effTrans V q s
            [ [negLit (headVar S Q t j), negLit (stateVar S Q t q.val),
               negLit (cellVar S Q t j s), posLit (stateVar S Q (t + 1) q'.val)],
              [negLit (headVar S Q t j), negLit (stateVar S Q t q.val),
               negLit (cellVar S Q t j s), posLit (cellVar S Q (t + 1) j ws)],
              [negLit (headVar S Q t j), negLit (stateVar S Q t q.val),
               negLit (cellVar S Q t j s), posLit (headVar S Q (t + 1) (movePos j d))] ]
      else []

/-- Acceptance clauses at step `S`: machine is in `V.accept` and not in any other state. -/
def acceptClauses (V : DTM) (S : Nat) : CNF :=
  let Q := V.numStates
  [posLit (stateVar S Q S V.accept.val)] ::
    (List.finRange V.numStates).flatMap fun q =>
      if q = V.accept then []
      else [[negLit (stateVar S Q S q.val), negLit (stateVar S Q S V.accept.val)]]

/-- Full Cook–Levin computation tableau CNF (clauses of length `≤ 4`). -/
def tableauCNF (V : DTM) (S P : Nat) (x : Bitstring) : CNF :=
  initClauses V S P x ++
  headUniqueClauses V S ++
  frameClauses V S ++
  transClauses V S ++
  acceptClauses V S

/-- 3-CNF form of the Cook–Levin tableau via Tseitin clause splitting. -/
def tableau3CNF (V : DTM) (S P : Nat) (x : Bitstring) : CNF :=
  to3CNF (tableauCNF V S P x)

theorem tableau3CNF_is3CNF (V : DTM) (S P : Nat) (x : Bitstring) :
    Is3CNF (tableau3CNF V S P x) :=
  to3CNF_is3CNF _

/-! ## Forward Direction: Accepting Run → Satisfying Assignment -/

private theorem evalCNF_flatMap_eq_true {α : Type} (xs : List α) (f : α → CNF) (a : Assignment)
    (h : ∀ x ∈ xs, evalCNF (f x) a = true) :
    evalCNF (xs.flatMap f) a = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, evalCNF_append, Bool.and_eq_true]
    exact ⟨h x (by simp), ih fun y hy => h y (by simp [hy])⟩

private theorem evalCNF_map_eq_true {α : Type} (xs : List α) (f : α → Clause) (a : Assignment)
    (h : ∀ x ∈ xs, evalClause (f x) a = true) :
    evalCNF (xs.map f) a = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalCNF, Bool.and_eq_true]
    exact ⟨h x (by simp), ih fun y hy => h y (by simp [hy])⟩

private theorem getD_eq_getElem?_of_lt (xs : Bitstring) (i : Nat) (hi : i < xs.length) :
    xs[i]? = some (xs.getD i false) := by
  simp [List.getD, hi]

private theorem bitstringSymAt_append_left (p w : Bitstring) (k : Nat) (hk : k < p.length) :
    bitstringSymAt (p ++ w) k = .bit (p.getD k false) := by
  unfold bitstringSymAt
  rw [List.getElem?_append_left hk, getD_eq_getElem?_of_lt p k hk]

private theorem bitstringSymAt_append_right (p w : Bitstring) (k : Nat) (hk : p.length ≤ k) :
    bitstringSymAt (p ++ w) k = bitstringSymAt w (k - p.length) := by
  unfold bitstringSymAt
  rw [List.getElem?_append_right hk]

private theorem eval_initClauses (V : DTM) (S P : Nat) (x w : Bitstring)
    (hS : 2 * x.length + 2 + P ≤ S)
    (hw : w.length ≤ P) :
    evalCNF (initClauses V S P x) (tableauAssign V S x w) = true := by
  have hpref_len : (pairPrefix x).length = 2 * x.length + 2 := pairPrefix_length x
  unfold initClauses
  rw [evalCNF_append, Bool.and_eq_true]
  constructor
  · simp only [evalCNF, evalClause, evalLit, posLit, Bool.or_false, Bool.and_true, Bool.and_eq_true]
    constructor
    · rw [tableauAssign_stateVar V S x w 0 V.start.val V.start.isLt]
      simp [runWithPos, initConfig]
    · rw [tableauAssign_headVar V S x w 0 S (by unfold tblWidth; omega)]
      simp [runWithPos]
  · apply evalCNF_flatMap_eq_true
    intro j hj
    have hjW : j < tblWidth S := List.mem_range.mp hj
    split
    · rename_i hjS
      simp only [evalCNF, evalClause, evalLit, posLit, Bool.or_false, Bool.and_true]
      rw [tableauAssign_cellVar V S x w 0 j .blank hjW]
      simp [runWithPos, initConfig, zipperCell_initTape, hjS]
    · rename_i hgeS
      split
      · rename_i hltPref
        simp only [evalCNF, evalClause, evalLit, posLit, Bool.or_false, Bool.and_true]
        rw [tableauAssign_cellVar V S x w 0 j (.bit ((pairPrefix x).getD (j - S) false)) hjW]
        simp only [runWithPos, initConfig, zipperCell_initTape, hgeS, ↓reduceIte,
          encodePair_eq_prefix_append]
        rw [bitstringSymAt_append_left (pairPrefix x) w (j - S) (by omega)]
        simp
      · rename_i hgePref
        split
        · rename_i hltWit
          unfold witnessCellClauses
          rw [evalCNF_append, Bool.and_eq_true]
          constructor
          · simp only [evalCNF, evalClause, evalLit, posLit, negLit, Bool.or_false, Bool.and_true,
              Bool.and_eq_true]
            rw [tableauAssign_cellVar V S x w 0 j .blank hjW,
                tableauAssign_cellVar V S x w 0 j (.bit false) hjW,
                tableauAssign_cellVar V S x w 0 j (.bit true) hjW]
            cases hsym : zipperCell (runWithPos V (initConfig V (encodePair x w)) S 0).1.tape
                (runWithPos V (initConfig V (encodePair x w)) S 0).2 j with
            | blank => simp
            | bit b => cases b <;> simp
          · split
            · rename_i hnext
              have hj1W : j + 1 < tblWidth S := by
                have hnext' : j + 1 < S + (pairPrefix x).length + P := of_decide_eq_true hnext
                unfold tblWidth; omega
              simp only [evalCNF, evalClause, evalLit, posLit, negLit, Bool.or_false, Bool.and_true]
              rw [tableauAssign_cellVar V S x w 0 j .blank hjW,
                  tableauAssign_cellVar V S x w 0 (j + 1) .blank hj1W]
              simp only [runWithPos, initConfig, zipperCell_initTape, encodePair_eq_prefix_append]
              have hgeS1 : ¬ (j + 1 < S) := by omega
              simp only [hgeS, hgeS1, ↓reduceIte]
              rw [bitstringSymAt_append_right (pairPrefix x) w (j - S) (by omega),
                  bitstringSymAt_append_right (pairPrefix x) w (j + 1 - S) (by omega)]
              unfold bitstringSymAt
              cases hget : w[j - S - (pairPrefix x).length]? with
              | some b => simp
              | none =>
                have hlen : w.length ≤ j - S - (pairPrefix x).length := by
                  by_cases hlt' : j - S - (pairPrefix x).length < w.length
                  · simp [List.getElem?_eq_getElem hlt'] at hget
                  · omega
                have hnone : w[j + 1 - S - (pairPrefix x).length]? = none :=
                  List.getElem?_eq_none (by omega)
                simp [hnone]
            · rfl
        · rename_i hgeWit
          simp only [evalCNF, evalClause, evalLit, posLit, Bool.or_false, Bool.and_true]
          rw [tableauAssign_cellVar V S x w 0 j .blank hjW]
          simp only [runWithPos, initConfig, zipperCell_initTape, hgeS, ↓reduceIte,
            encodePair_eq_prefix_append]
          rw [bitstringSymAt_append_right (pairPrefix x) w (j - S) (by omega)]
          unfold bitstringSymAt
          have hnone : w[j - S - (pairPrefix x).length]? = none :=
            List.getElem?_eq_none (by omega)
          simp [hnone]

private theorem eval_headUniqueClauses (V : DTM) (S : Nat) (x w : Bitstring) :
    evalCNF (headUniqueClauses V S) (tableauAssign V S x w) = true := by
  unfold headUniqueClauses
  apply evalCNF_flatMap_eq_true; intro t _
  apply evalCNF_flatMap_eq_true; intro j₁ hj₁
  apply evalCNF_flatMap_eq_true; intro j₂ hj₂
  have hj₁W : j₁ < tblWidth S := List.mem_range.mp hj₁
  have hj₂W : j₂ < tblWidth S := List.mem_range.mp hj₂
  split
  · rename_i hne
    simp only [evalCNF, evalClause, evalLit, negLit, Bool.or_false, Bool.and_true]
    rw [tableauAssign_headVar V S x w t j₁ hj₁W, tableauAssign_headVar V S x w t j₂ hj₂W]
    by_cases h1 : (runWithPos V (initConfig V (encodePair x w)) S t).2 = j₁
    · simp [h1, hne]
    · simp [h1]
  · rfl

private theorem eval_frameClauses (V : DTM) (S : Nat) (x w : Bitstring) :
    evalCNF (frameClauses V S) (tableauAssign V S x w) = true := by
  unfold frameClauses
  apply evalCNF_flatMap_eq_true; intro t ht
  have htS : t < S := List.mem_range.mp ht
  apply evalCNF_flatMap_eq_true; intro j hj
  have hjW : j < tblWidth S := List.mem_range.mp hj
  apply evalCNF_map_eq_true; intro s _
  simp only [evalClause, evalLit, posLit, negLit, Bool.or_false]
  rw [tableauAssign_headVar V S x w t j hjW,
      tableauAssign_cellVar V S x w t j s hjW,
      tableauAssign_cellVar V S x w (t + 1) j s hjW]
  by_cases hh : (runWithPos V (initConfig V (encodePair x w)) S t).2 = j
  · simp [hh]
  · have hbd := runWithPos_bounds V (initConfig V (encodePair x w)) S t (by omega)
    have hpos : (effTrans V (runWithPos V (initConfig V (encodePair x w)) S t).1.state
        (runWithPos V (initConfig V (encodePair x w)) S t).1.tape.head).2.2 = .left →
        0 < (runWithPos V (initConfig V (encodePair x w)) S t).2 := fun _ => by omega
    have hstep :
        zipperCell (runWithPos V (initConfig V (encodePair x w)) S (t + 1)).1.tape
          (runWithPos V (initConfig V (encodePair x w)) S (t + 1)).2 j =
        zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
          (runWithPos V (initConfig V (encodePair x w)) S t).2 j := by
      simp only [runWithPos, stepConfig_eq_effTrans]
      rw [zipperCell_moveTape _ _ _ _ _ hpos]
      have hne : j ≠ (runWithPos V (initConfig V (encodePair x w)) S t).2 := Ne.symm hh
      simp [hne]
    rw [hstep]
    by_cases hs : zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
        (runWithPos V (initConfig V (encodePair x w)) S t).2 j = s <;> simp [hh, hs]

private theorem eval_transClauses (V : DTM) (S : Nat) (x w : Bitstring) :
    evalCNF (transClauses V S) (tableauAssign V S x w) = true := by
  unfold transClauses
  apply evalCNF_flatMap_eq_true; intro t ht
  have htS : t < S := List.mem_range.mp ht
  apply evalCNF_flatMap_eq_true; intro j hj
  have hjW : j < tblWidth S := List.mem_range.mp hj
  split
  · rename_i hjInt
    apply evalCNF_flatMap_eq_true; intro q _
    apply evalCNF_flatMap_eq_true; intro s _
    dsimp only
    simp only [evalCNF, evalClause, evalLit, posLit, negLit, Bool.or_false, Bool.and_true,
      Bool.and_eq_true]
    have hmoveW : movePos j (effTrans V q s).2.2 < tblWidth S := by
      cases (effTrans V q s).2.2 <;> simp only [movePos, tblWidth] <;> omega
    rw [tableauAssign_headVar V S x w t j hjW,
        tableauAssign_stateVar V S x w t q.val q.isLt,
        tableauAssign_cellVar V S x w t j s hjW,
        tableauAssign_stateVar V S x w (t + 1) (effTrans V q s).1.val (effTrans V q s).1.isLt,
        tableauAssign_cellVar V S x w (t + 1) j (effTrans V q s).2.1 hjW,
        tableauAssign_headVar V S x w (t + 1) (movePos j (effTrans V q s).2.2) hmoveW]
    by_cases hh : (runWithPos V (initConfig V (encodePair x w)) S t).2 = j
    · by_cases hq : (runWithPos V (initConfig V (encodePair x w)) S t).1.state.val = q.val
      · have hqFin : (runWithPos V (initConfig V (encodePair x w)) S t).1.state = q :=
          Fin.ext hq
        have hcell_head :
            zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
              (runWithPos V (initConfig V (encodePair x w)) S t).2 j =
            (runWithPos V (initConfig V (encodePair x w)) S t).1.tape.head := by
          unfold zipperCell; simp [hh]
        by_cases hs : zipperCell (runWithPos V (initConfig V (encodePair x w)) S t).1.tape
            (runWithPos V (initConfig V (encodePair x w)) S t).2 j = s
        · have hhead_eq : (runWithPos V (initConfig V (encodePair x w)) S t).1.tape.head = s :=
            hcell_head.symm.trans hs
          have hpos : (effTrans V q s).2.2 = .left → 0 < j := fun _ => hjInt.1
          have hst1 : (runWithPos V (initConfig V (encodePair x w)) S (t + 1)).1.state =
              (effTrans V q s).1 := by
            simp only [runWithPos, stepConfig_eq_effTrans, hqFin, hhead_eq]
          have hhd1 : (runWithPos V (initConfig V (encodePair x w)) S (t + 1)).2 =
              movePos j (effTrans V q s).2.2 := by
            simp only [runWithPos, hh, hqFin, hhead_eq]
          have hcl1 :
              zipperCell (runWithPos V (initConfig V (encodePair x w)) S (t + 1)).1.tape
                (runWithPos V (initConfig V (encodePair x w)) S (t + 1)).2 j =
              (effTrans V q s).2.1 := by
            simp only [runWithPos, stepConfig_eq_effTrans, hh, hqFin, hhead_eq]
            rw [zipperCell_moveTape _ _ _ _ _ hpos]
            simp
          rw [hh] at hs
          rw [hhd1] at hcl1
          simp [hh, hq, hs, hst1, hhd1, hcl1]
        · rw [hh] at hs
          simp [hh, hq, hs]
      · simp [hh, hq]
    · simp [hh]
  · rfl

private theorem eval_acceptClauses (V : DTM) (S : Nat) (x w : Bitstring)
    (hacc : acceptsIn V S (encodePair x w) = true) :
    evalCNF (acceptClauses V S) (tableauAssign V S x w) = true := by
  have hstS : (runWithPos V (initConfig V (encodePair x w)) S S).1.state = V.accept := by
    rw [runWithPos_fst]
    unfold acceptsIn at hacc
    exact beq_iff_eq.mp hacc
  unfold acceptClauses
  simp only [evalCNF, Bool.and_eq_true]
  constructor
  · simp only [evalClause, evalLit, posLit, Bool.or_false]
    rw [tableauAssign_stateVar V S x w S V.accept.val V.accept.isLt, hstS]
    simp
  · apply evalCNF_flatMap_eq_true
    intro q _
    split
    · rfl
    · rename_i hne
      simp only [evalCNF, evalClause, evalLit, negLit, Bool.or_false, Bool.and_true]
      rw [tableauAssign_stateVar V S x w S q.val q.isLt,
          tableauAssign_stateVar V S x w S V.accept.val V.accept.isLt, hstS]
      have hvalne : V.accept.val ≠ q.val := fun h => hne (Fin.ext h.symm)
      simp [hvalne]

theorem tableauCNF_satisfiable_of_accepts (V : DTM) (S P : Nat) (x w : Bitstring)
    (hS : 2 * x.length + 2 + P ≤ S)
    (hw : w.length ≤ P)
    (hacc : acceptsIn V S (encodePair x w) = true) :
    Satisfiable (tableauCNF V S P x) := by
  refine ⟨tableauAssign V S x w, ?_⟩
  have hpref : (pairPrefix x).length = 2 * x.length + 2 := pairPrefix_length x
  have hW : S + (pairPrefix x).length + P ≤ tblWidth S := by
    unfold tblWidth; omega
  unfold tableauCNF
  simp only [evalCNF_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact eval_initClauses V S P x w hS hw
  · exact eval_headUniqueClauses V S x w
  · exact eval_frameClauses V S x w
  · exact eval_transClauses V S x w
  · exact eval_acceptClauses V S x w hacc

/-! ## Backward Direction: Satisfying Assignment → Accepting Witness -/

/-- Extract the witness bitstring from row `t = 0` of a satisfying assignment `a`. -/
def extractWitnessAux (S Q base : Nat) (a : Assignment) : Nat → Nat → Bitstring
  | _, 0 => []
  | idx, rem + 1 =>
    if a (cellVar S Q 0 (base + idx) .blank) then []
    else a (cellVar S Q 0 (base + idx) (.bit true)) :: extractWitnessAux S Q base a (idx + 1) rem

theorem extractWitnessAux_length_le (S Q base : Nat) (a : Assignment) :
    ∀ (idx rem : Nat), (extractWitnessAux S Q base a idx rem).length ≤ rem
  | _, 0 => Nat.le_refl 0
  | idx, rem + 1 => by
    unfold extractWitnessAux
    split
    · simp
    · simp only [List.length_cons]
      have := extractWitnessAux_length_le S Q base a (idx + 1) rem
      omega

private theorem witness_blank_propagate (S Q base P : Nat) (a : Assignment)
    (hmono : ∀ j, base ≤ j → j + 1 < base + P →
      a (cellVar S Q 0 j .blank) = true → a (cellVar S Q 0 (j + 1) .blank) = true) :
    ∀ (k j : Nat), base ≤ j → j + k < base + P →
      a (cellVar S Q 0 j .blank) = true → a (cellVar S Q 0 (j + k) .blank) = true
  | 0, j, _, _, hb => by simpa using hb
  | k + 1, j, hge, hlt, hb => by
    have h1 := witness_blank_propagate S Q base P a hmono k j hge (by omega) hb
    have h2 := hmono (j + k) (by omega) (by omega) h1
    simpa [Nat.add_assoc] using h2

private theorem extractWitnessAux_correct (S Q base P : Nat) (a : Assignment)
    (halo : ∀ j, base ≤ j → j < base + P →
      a (cellVar S Q 0 j .blank) = true ∨
      a (cellVar S Q 0 j (.bit false)) = true ∨
      a (cellVar S Q 0 j (.bit true)) = true)
    (hmono : ∀ j, base ≤ j → j + 1 < base + P →
      a (cellVar S Q 0 j .blank) = true → a (cellVar S Q 0 (j + 1) .blank) = true) :
    ∀ (rem idx : Nat), idx + rem = P →
      ∀ k < rem,
        a (cellVar S Q 0 (base + idx + k)
          (bitstringSymAt (extractWitnessAux S Q base a idx rem) k)) = true
  | 0, _, _, k, hk => by omega
  | rem + 1, idx, hsum, k, hk => by
    unfold extractWitnessAux
    split
    · rename_i hblk
      have hnone : bitstringSymAt [] k = .blank := by simp [bitstringSymAt]
      rw [hnone]
      exact witness_blank_propagate S Q base P a hmono k (base + idx) (by omega) (by omega) hblk
    · rename_i hnotblk
      cases k with
      | zero =>
        simp only [Nat.add_zero, bitstringSymAt, List.getElem?_cons_zero]
        by_cases h1 : a (cellVar S Q 0 (base + idx) (.bit true)) = true
        · simp [h1]
        · have hf : a (cellVar S Q 0 (base + idx) (.bit true)) = false :=
            Bool.eq_false_iff.mpr h1
          have hb : a (cellVar S Q 0 (base + idx) .blank) = false :=
            Bool.eq_false_iff.mpr hnotblk
          have hor := halo (base + idx) (by omega) (by omega)
          rcases hor with h | h | h
          · exact absurd h hnotblk
          · simp [hf, h]
          · exact absurd h h1
      | succ k' =>
        simp only [bitstringSymAt, List.getElem?_cons_succ]
        have ih := extractWitnessAux_correct S Q base P a halo hmono rem (idx + 1)
          (by omega) k' (by omega)
        have hidx : base + (idx + 1) + k' = base + idx + (k' + 1) := by omega
        rwa [hidx] at ih

private theorem mem_of_evalCNF_flatMap {α : Type} {xs : List α} {f : α → CNF} {a : Assignment}
    (heval : evalCNF (xs.flatMap f) a = true) {x : α} (hx : x ∈ xs) :
    evalCNF (f x) a = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.flatMap_cons, evalCNF_append, Bool.and_eq_true] at heval
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact heval.1
    · exact ih heval.2 hmem

private theorem mem_of_evalCNF_map {α : Type} {xs : List α} {f : α → Clause} {a : Assignment}
    (heval : evalCNF (xs.map f) a = true) {x : α} (hx : x ∈ xs) :
    evalClause (f x) a = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, evalCNF, Bool.and_eq_true] at heval
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact heval.1
    · exact ih heval.2 hmem

theorem accepts_of_tableauCNF_satisfiable (V : DTM) (S P : Nat) (x : Bitstring)
    (hS : 2 * x.length + 2 + P ≤ S)
    (hsat : Satisfiable (tableauCNF V S P x)) :
    ∃ w : Bitstring, w.length ≤ P ∧ acceptsIn V S (encodePair x w) = true := by
  rcases hsat with ⟨a, ha⟩
  unfold tableauCNF at ha
  simp only [evalCNF_append, Bool.and_eq_true] at ha
  rcases ha with ⟨⟨⟨⟨hinit, huniq⟩, hframe⟩, htrans⟩, hacc⟩
  let Q := V.numStates
  let W := tblWidth S
  let pref := pairPrefix x
  have hpref_len : pref.length = 2 * x.length + 2 := pairPrefix_length x
  have hW_bound : S + pref.length + P ≤ W := by unfold W tblWidth; omega
  -- Split `hinit`
  unfold initClauses at hinit
  rw [evalCNF_append, Bool.and_eq_true] at hinit
  rcases hinit with ⟨hinit0, hinitCells⟩
  simp only [evalCNF, evalClause, evalLit, posLit, Bool.false_eq_true, ↓reduceIte,
    Bool.or_false, Bool.and_true, Bool.and_eq_true] at hinit0
  have hstart0 : a (stateVar S Q 0 V.start.val) = true := hinit0.1
  have hhead0 : a (headVar S Q 0 S) = true := hinit0.2
  -- Witness cell properties on `[S + pref.length, S + pref.length + P)`
  have hwit_eval : ∀ j, S + pref.length ≤ j → j < S + pref.length + P →
      evalCNF (witnessCellClauses S Q j (decide (j + 1 < S + pref.length + P))) a = true := by
    intro j hj1 hj2
    have hjW : j < W := by omega
    have hcell := mem_of_evalCNF_flatMap hinitCells (List.mem_range.mpr hjW)
    have h1 : ¬ (j < S) := by omega
    have h2 : ¬ (j < S + pref.length) := by omega
    simpa [pref, Q, h1, h2, hj2] using hcell
  have halo : ∀ j, S + pref.length ≤ j → j < S + pref.length + P →
      a (cellVar S Q 0 j .blank) = true ∨
      a (cellVar S Q 0 j (.bit false)) = true ∨
      a (cellVar S Q 0 j (.bit true)) = true := by
    intro j hj1 hj2
    have hw := hwit_eval j hj1 hj2
    unfold witnessCellClauses at hw
    rw [evalCNF_append, Bool.and_eq_true] at hw
    have h1 := hw.1
    simp only [evalCNF, evalClause, evalLit, posLit, Bool.false_eq_true, ↓reduceIte,
      Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true] at h1
    rcases h1.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hmono : ∀ j, S + pref.length ≤ j → j + 1 < S + pref.length + P →
      a (cellVar S Q 0 j .blank) = true → a (cellVar S Q 0 (j + 1) .blank) = true := by
    intro j hj1 hj2 hblk
    have hw := hwit_eval j hj1 (by omega)
    unfold witnessCellClauses at hw
    rw [evalCNF_append, Bool.and_eq_true] at hw
    have h2 := hw.2
    simp only [hj2, decide_true, evalCNF, evalClause, evalLit, posLit, negLit,
      Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.and_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h2
    rcases h2 with h | h
    · rw [hblk] at h; cases h
    · exact h
  -- Define witness `w`
  let w : Bitstring := extractWitnessAux S Q (S + pref.length) a 0 P
  have hw_len : w.length ≤ P := extractWitnessAux_length_le S Q (S + pref.length) a 0 P
  refine ⟨w, hw_len, ?_⟩
  -- Row `t = 0` matches `initTape (encodePair x w)` on all `j < W`
  have hcells0 : ∀ j < W,
      a (cellVar S Q 0 j (zipperCell (initTape (encodePair x w)) S j)) = true := by
    intro j hjW
    have hcell := mem_of_evalCNF_flatMap hinitCells (List.mem_range.mpr hjW)
    rw [zipperCell_initTape]
    by_cases h1 : j < S
    · simp only [h1, ↓reduceIte] at hcell ⊢
      simpa [evalCNF, evalClause, evalLit, posLit] using hcell
    · simp only [h1, ↓reduceIte] at hcell ⊢
      rw [encodePair_eq_prefix_append]
      by_cases h2 : j < S + pref.length
      · have h2' : j < S + (pairPrefix x).length := h2
        simp only [pref, h2', ↓reduceIte] at hcell
        rw [bitstringSymAt_append_left (pairPrefix x) w (j - S) (by omega)]
        simpa [evalCNF, evalClause, evalLit, posLit, pref] using hcell
      · have h2' : ¬ (j < S + (pairPrefix x).length) := h2
        rw [bitstringSymAt_append_right (pairPrefix x) w (j - S) (by omega)]
        by_cases h3 : j < S + pref.length + P
        · have hc := extractWitnessAux_correct S Q (S + pref.length) P a halo hmono P 0
            (by omega) (j - S - pref.length) (by omega)
          have hidx : S + pref.length + 0 + (j - S - pref.length) = j := by omega
          rw [hidx] at hc
          exact hc
        · have h3' : ¬ (j < S + (pairPrefix x).length + P) := h3
          simp only [pref, h2', h3', ↓reduceIte] at hcell
          unfold bitstringSymAt
          have hnone : w[j - S - (pairPrefix x).length]? = none :=
            List.getElem?_eq_none (by omega)
          rw [hnone]
          simpa [evalCNF, evalClause, evalLit, posLit] using hcell
  -- Main induction: for all `t ≤ S`, `a` matches `runWithPos V (initConfig V (encodePair x w)) S t`
  have hind : ∀ t ≤ S,
      let (cfg, h) := runWithPos V (initConfig V (encodePair x w)) S t
      a (stateVar S Q t cfg.state.val) = true ∧
      a (headVar S Q t h) = true ∧
      ∀ j < W, a (cellVar S Q t j (zipperCell cfg.tape h j)) = true := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [runWithPos, initConfig]
      exact ⟨hstart0, hhead0, hcells0⟩
    | succ t ih =>
      intro htS
      have htLt : t < S := by omega
      rcases ih (by omega) with ⟨hst, hhd, hcls⟩
      let cfg := (runWithPos V (initConfig V (encodePair x w)) S t).1
      let h := (runWithPos V (initConfig V (encodePair x w)) S t).2
      have hbd := runWithPos_bounds V (initConfig V (encodePair x w)) S t (by omega)
      have hhW : h < W := by unfold W tblWidth; omega
      have hhInt : 0 < h ∧ h < 2 * S := by omega
      have hheadCell : zipperCell cfg.tape h h = cfg.tape.head := by
        unfold zipperCell; simp
      have hsym : a (cellVar S Q t h cfg.tape.head) = true := by
        rw [← hheadCell]; exact hcls h hhW
      -- Apply `transClauses` at `(t, h, cfg.state, cfg.tape.head)`
      have ht1 := mem_of_evalCNF_flatMap htrans (List.mem_range.mpr htLt)
      have ht2 := mem_of_evalCNF_flatMap ht1 (List.mem_range.mpr hhW)
      simp only [hhInt, and_self, ↓reduceIte] at ht2
      have ht3 := mem_of_evalCNF_flatMap ht2 (List.mem_finRange cfg.state)
      have ht4 := mem_of_evalCNF_flatMap ht3 (mem_allSyms cfg.tape.head)
      simp only [evalCNF, evalClause, evalLit, posLit, negLit, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht4
      rcases ht4 with ⟨hc_st, hc_sym, hc_hd⟩
      have hnext_st : a (stateVar S Q (t + 1) (effTrans V cfg.state cfg.tape.head).1.val) = true := by
        rcases hc_st with h1 | h2 | h3 | h4
        · rw [hhd] at h1; cases h1
        · rw [hst] at h2; cases h2
        · rw [hsym] at h3; cases h3
        · exact h4
      have hnext_sym : a (cellVar S Q (t + 1) h (effTrans V cfg.state cfg.tape.head).2.1) = true := by
        rcases hc_sym with h1 | h2 | h3 | h4
        · rw [hhd] at h1; cases h1
        · rw [hst] at h2; cases h2
        · rw [hsym] at h3; cases h3
        · exact h4
      have hnext_hd : a (headVar S Q (t + 1) (movePos h (effTrans V cfg.state cfg.tape.head).2.2)) = true := by
        rcases hc_hd with h1 | h2 | h3 | h4
        · rw [hhd] at h1; cases h1
        · rw [hst] at h2; cases h2
        · rw [hsym] at h3; cases h3
        · exact h4
      simp only [runWithPos, stepConfig_eq_effTrans]
      refine ⟨hnext_st, hnext_hd, ?_⟩
      intro j hjW
      have hpos : (effTrans V cfg.state cfg.tape.head).2.2 = .left → 0 < h := fun _ => hhInt.1
      rw [zipperCell_moveTape _ _ _ _ _ hpos]
      by_cases hjh : j = h
      · subst hjh
        simpa using hnext_sym
      · simp only [hjh, ↓reduceIte]
        -- `a (headVar S Q t j) = false` by `headUniqueClauses`
        have hu1 := mem_of_evalCNF_flatMap huniq (List.mem_range.mpr htLt)
        have hu2 := mem_of_evalCNF_flatMap hu1 (List.mem_range.mpr hhW)
        have hu3 := mem_of_evalCNF_flatMap hu2 (List.mem_range.mpr hjW)
        have hne_hj : h ≠ j := Ne.symm hjh
        simp only [hne_hj, ne_eq, not_false_eq_true, evalCNF, evalClause, evalLit,
          negLit, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.and_true,
          Bool.or_eq_true, Bool.not_eq_true'] at hu3
        have hhd_j : a (headVar S Q t j) = false := by
          rcases hu3 with h1 | h2
          · rw [hhd] at h1; cases h1
          · exact h2
        -- Apply `frameClauses` at `(t, j, zipperCell cfg.tape h j)`
        have hf1 := mem_of_evalCNF_flatMap hframe (List.mem_range.mpr htLt)
        have hf2 := mem_of_evalCNF_flatMap hf1 (List.mem_range.mpr hjW)
        have hf3 := mem_of_evalCNF_map hf2 (mem_allSyms (zipperCell cfg.tape h j))
        simp only [evalClause, evalLit, posLit, negLit, Bool.false_eq_true, ↓reduceIte,
          Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at hf3
        have hcj := hcls j hjW
        rcases hf3 with h1 | h2 | h3
        · rw [hhd_j] at h1; cases h1
        · rw [hcj] at h2; cases h2
        · exact h3
  -- Conclude acceptance at step `S`
  rcases hind S (Nat.le_refl S) with ⟨hstS, _, _⟩
  unfold acceptClauses at hacc
  simp only [evalCNF, evalClause, evalLit, posLit, Bool.false_eq_true, ↓reduceIte,
    Bool.or_false, Bool.and_eq_true] at hacc
  rcases hacc with ⟨hacc_yes, hacc_uniq⟩
  have hst_eq : (runWithPos V (initConfig V (encodePair x w)) S S).1.state = V.accept := by
    by_cases hne : (runWithPos V (initConfig V (encodePair x w)) S S).1.state = V.accept
    · exact hne
    · exfalso
      have hu := mem_of_evalCNF_flatMap hacc_uniq
        (List.mem_finRange (runWithPos V (initConfig V (encodePair x w)) S S).1.state)
      simp only [hne, evalCNF, evalClause, evalLit, negLit, Bool.false_eq_true, ↓reduceIte,
        Bool.or_false, Bool.and_true, Bool.or_eq_true, Bool.not_eq_true'] at hu
      rcases hu with h1 | h2
      · rw [hstS] at h1; cases h1
      · rw [hacc_yes] at h2; cases h2
  rw [runWithPos_fst] at hst_eq
  unfold acceptsIn
  exact beq_iff_eq.mpr hst_eq

/-! ## Equisatisfiability & Semantic Cook–Levin Theorem -/

/-- Exact equisatisfiability of `tableau3CNF V S P x` with the existence of a witness `w`
of length `≤ P` accepted by `V` within `S` steps. -/
theorem tableau3CNF_equisat (V : DTM) (S P : Nat) (x : Bitstring)
    (hS : 2 * x.length + 2 + P ≤ S) :
    Satisfiable (tableau3CNF V S P x) ↔
      ∃ w : Bitstring, w.length ≤ P ∧ acceptsIn V S (encodePair x w) = true := by
  unfold tableau3CNF
  rw [← to3CNF_equisat]
  exact ⟨accepts_of_tableauCNF_satisfiable V S P x hS,
    fun ⟨w, hw, hacc⟩ => tableauCNF_satisfiable_of_accepts V S P x w hS hw hacc⟩

/-- **Semantic Cook–Levin Theorem:** Every language `L ∈ NP` reduces semantically
(via a polynomial-time/polynomial-size 3-SAT tableau) to `ThreeSATLang`. -/
theorem cook_levin_semantic {L : DecisionLanguage} (hNP : InNP L) :
    ∃ (V : DTM) (S P : Nat → Nat),
      PolyBound S ∧ PolyBound P ∧
      ∀ x : Bitstring,
        L x ↔ ThreeSATLang (encodeCNF (tableau3CNF V (S x.length) (P x.length) x)) := by
  rcases hNP with ⟨V, T, p, ⟨cT, dT, hPolyT⟩, hPolyP, hHalts, hIff⟩
  let B : Nat → Nat := fun n => 2 * n + 2 + p n
  have hPolyB : PolyBound B :=
    polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id) (polyBound_const 2))
      hPolyP
  let T' : Nat → Nat := fun m => cT * (m ^ dT + 1)
  have hPolyT' : PolyBound T' := ⟨cT, dT, fun _ => Nat.le_refl _⟩
  let S : Nat → Nat := fun n => T' (B n) + B n
  have hPolyS : PolyBound S := polyBound_add (polyBound_comp hPolyT' hPolyB) hPolyB
  refine ⟨V, S, p, hPolyS, hPolyP, ?_⟩
  intro x
  have hS_ge : 2 * x.length + 2 + p x.length ≤ S x.length := by
    dsimp only [S, B]; omega
  have hTS : ∀ w : Bitstring, w.length ≤ p x.length →
      T (encodePair x w).length ≤ S x.length := by
    intro w hw
    have hlen : (encodePair x w).length ≤ B x.length := by
      rw [encodePair_eq_prefix_append, List.length_append, pairPrefix_length]
      dsimp only [B]; omega
    have h1 := hPolyT (encodePair x w).length
    have hpow : (encodePair x w).length ^ dT ≤ (B x.length) ^ dT :=
      Nat.pow_le_pow_left hlen dT
    have hmul : cT * ((encodePair x w).length ^ dT + 1) ≤ cT * ((B x.length) ^ dT + 1) :=
      Nat.mul_le_mul_left cT (Nat.add_le_add_right hpow 1)
    dsimp only [S, T']
    omega
  have hacc_eq : ∀ w : Bitstring, w.length ≤ p x.length →
      acceptsIn V (S x.length) (encodePair x w) =
      acceptsIn V (T (encodePair x w).length) (encodePair x w) := by
    intro w hw
    have hle := hTS w hw
    have hhalt := hHalts x w
    unfold haltsIn at hhalt
    have hst :
        (runDTM V (T (encodePair x w).length) (initConfig V (encodePair x w))).state = V.accept ∨
        (runDTM V (T (encodePair x w).length) (initConfig V (encodePair x w))).state = V.reject := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hhalt
    have hsplit : S x.length = T (encodePair x w).length + (S x.length - T (encodePair x w).length) := by
      omega
    unfold acceptsIn
    rw [hsplit, runDTM_add, runDTM_halted V _ _ hst]
  rw [hIff x]
  unfold ThreeSATLang
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨tableau3CNF V (S x.length) (p x.length) x, rfl, tableau3CNF_is3CNF _ _ _ _, ?_⟩
    rw [tableau3CNF_equisat V (S x.length) (p x.length) x hS_ge]
    exact ⟨w, hw, by rw [hacc_eq w hw]; exact hacc⟩
  · rintro ⟨φ, hφ, _, hsat⟩
    have hφ_eq : φ = tableau3CNF V (S x.length) (p x.length) x := encodeCNF_injective hφ
    rw [hφ_eq, tableau3CNF_equisat V (S x.length) (p x.length) x hS_ge] at hsat
    rcases hsat with ⟨w, hw, hacc⟩
    exact ⟨w, hw, by rw [← hacc_eq w hw]; exact hacc⟩

end Theory.Ground.CookLevinTableau
