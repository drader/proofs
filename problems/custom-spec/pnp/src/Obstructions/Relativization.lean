import Core.Defs
import Theory.Ground.Reductions

/-!
# Relativization Barrier (Baker–Gill–Solovay, 1975)

Formalization of the classical Relativization Barrier for P vs NP:
- Oracle Deterministic Turing Machines (`OracleDTM`) with a standard work tape
  and a write-only, query-resetting oracle tape (`qBuf`).
- Relativized complexity classes `InPOracle O L`, `InNPOracle O L`, and
  `PEqNPOracle O`.
- **Separation (`exists_oracle_P_neq_NP`):** There exists an oracle `O` such
  that `¬ PEqNPOracle O`, proved via stage-wise diagonalization over an explicit
  enumeration of `(OracleDTM, c, d)` against the unary-length language
  `L_O(x) ↔ ∃ y, y.length = x.length ∧ O y = true`.
- **Collapse (`exists_oracle_P_eq_NP`):** There exists an oracle `O` such that
  `PEqNPOracle O`, proved via a query-length-stratified universal NP oracle
  defined by well-founded recursion on query length (non-circular because an
  oracle machine running for `t` steps can only issue queries of length `≤ t`,
  strictly shorter than its padded outer query).
- **Combined theorem (`baker_gill_solovay`):**
  `(∃ O : Oracle, PEqNPOracle O) ∧ (∃ O : Oracle, ¬ PEqNPOracle O)`.

Zero `sorry`s, zero custom axioms.
-/

namespace Obstructions.Relativization

open Core.Defs
open Theory.Ground.Reductions

/-! ## Section 1: Oracle DTM Model & Relativized Classes -/

/-- An oracle is a total Boolean predicate on binary strings. -/
abbrev Oracle := Bitstring → Bool

/-- One transition action of an Oracle DTM with `n` control states. -/
inductive OracleAction (n : Nat) where
  | step (next : Fin n) (write : TapeSymbol) (dir : Move) (qWrite : Option Bool)
  | query (onTrue : Fin n) (onFalse : Fin n)
  deriving DecidableEq

/-- Single-work-tape Deterministic Turing Machine augmented with a write-only
oracle query buffer that resets to `[]` upon each oracle query. -/
structure OracleDTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  transition : Fin numStates → TapeSymbol → OracleAction numStates

/-- Configuration of an Oracle DTM: control state, work tape, and query buffer. -/
structure OracleConfig (M : OracleDTM) where
  state : Fin M.numStates
  work : Tape
  qBuf : Bitstring

/-- Single deterministic step of `M` relative to oracle `O`.
`accept` and `reject` are absorbing halting states. -/
def stepOracle (M : OracleDTM) (O : Oracle) (cfg : OracleConfig M) : OracleConfig M :=
  if cfg.state = M.accept ∨ cfg.state = M.reject then
    cfg
  else
    match M.transition cfg.state cfg.work.head with
    | OracleAction.step next write dir qWrite =>
      let nextQ := match qWrite with
        | none => cfg.qBuf
        | some b => cfg.qBuf ++ [b]
      { state := next, work := moveTape cfg.work write dir, qBuf := nextQ }
    | OracleAction.query onTrue onFalse =>
      let next := if O cfg.qBuf then onTrue else onFalse
      { state := next, work := cfg.work, qBuf := [] }

/-- Run `M` with oracle `O` for `t` steps starting from `cfg`. -/
def runOracle (M : OracleDTM) (O : Oracle) : Nat → OracleConfig M → OracleConfig M
  | 0, cfg => cfg
  | t + 1, cfg => runOracle M O t (stepOracle M O cfg)

/-- Initial configuration of `M` on input `x`. -/
def initOracleConfig (M : OracleDTM) (x : Bitstring) : OracleConfig M :=
  { state := M.start, work := initTape x, qBuf := [] }

/-- Returns `true` iff `M^O` is in `accept` after `t` steps on input `x`. -/
def oracleAcceptsIn (M : OracleDTM) (O : Oracle) (t : Nat) (x : Bitstring) : Bool :=
  (runOracle M O t (initOracleConfig M x)).state == M.accept

/-- Returns `true` iff `M^O` has reached `accept` or `reject` within `t` steps. -/
def oracleHaltsIn (M : OracleDTM) (O : Oracle) (t : Nat) (x : Bitstring) : Bool :=
  let s := (runOracle M O t (initOracleConfig M x)).state
  s == M.accept || s == M.reject

/-- `M^O` decides `L` within time bound `T`. -/
def OracleDecidesInTime (M : OracleDTM) (O : Oracle) (T : Nat → Nat) (L : DecisionLanguage) : Prop :=
  ∀ x : Bitstring,
    oracleHaltsIn M O (T x.length) x = true ∧
    (L x ↔ oracleAcceptsIn M O (T x.length) x = true)

/-- Relativized complexity class **P^O**. -/
def InPOracle (O : Oracle) (L : DecisionLanguage) : Prop :=
  ∃ (M : OracleDTM) (c d : Nat),
    OracleDecidesInTime M O (fun n => c * (n ^ d + 1)) L

/-- Relativized complexity class **NP^O** with explicit polynomial certificate
and verifier time bounds. -/
def InNPOracle (O : Oracle) (L : DecisionLanguage) : Prop :=
  ∃ (V : OracleDTM) (cT dT cP dP : Nat),
    (∀ x w : Bitstring,
      oracleHaltsIn V O (cT * ((encodePair x w).length ^ dT + 1)) (encodePair x w) = true) ∧
    (∀ x : Bitstring,
      L x ↔ ∃ w : Bitstring,
        w.length ≤ cP * (x.length ^ dP + 1) ∧
        oracleAcceptsIn V O (cT * ((encodePair x w).length ^ dT + 1)) (encodePair x w) = true)

/-- The relativized equality `P^O = NP^O` (equivalently `NP^O ⊆ P^O`). -/
def PEqNPOracle (O : Oracle) : Prop :=
  ∀ L : DecisionLanguage, InNPOracle O L → InPOracle O L

theorem runOracle_add (M : OracleDTM) (O : Oracle) (t1 t2 : Nat) (cfg : OracleConfig M) :
    runOracle M O (t1 + t2) cfg = runOracle M O t2 (runOracle M O t1 cfg) := by
  induction t1 generalizing cfg with
  | zero => simp [runOracle]
  | succ t1 ih =>
    rw [Nat.succ_add]
    exact ih (stepOracle M O cfg)

theorem stepOracle_halted (M : OracleDTM) (O : Oracle) (cfg : OracleConfig M)
    (h : cfg.state = M.accept ∨ cfg.state = M.reject) :
    stepOracle M O cfg = cfg := by
  simp [stepOracle, h]

theorem runOracle_halted (M : OracleDTM) (O : Oracle) (t : Nat) (cfg : OracleConfig M)
    (h : cfg.state = M.accept ∨ cfg.state = M.reject) :
    runOracle M O t cfg = cfg := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runOracle, stepOracle_halted M O cfg h]
    exact ih

theorem oracleHaltsIn_mono (M : OracleDTM) (O : Oracle) (t1 t2 : Nat) (x : Bitstring)
    (hle : t1 ≤ t2) (hh : oracleHaltsIn M O t1 x = true) :
    oracleHaltsIn M O t2 x = true ∧
    oracleAcceptsIn M O t2 x = oracleAcceptsIn M O t1 x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hst : (runOracle M O t1 (initOracleConfig M x)).state = M.accept ∨
      (runOracle M O t1 (initOracleConfig M x)).state = M.reject := by
    unfold oracleHaltsIn at hh
    simp only [Bool.or_eq_true, beq_iff_eq] at hh
    exact hh
  have heq : runOracle M O (t1 + k) (initOracleConfig M x) =
      runOracle M O t1 (initOracleConfig M x) := by
    rw [runOracle_add]
    exact runOracle_halted M O k _ hst
  constructor
  · unfold oracleHaltsIn
    rw [heq]
    exact hh
  · unfold oracleAcceptsIn
    rw [heq]

/-- List of all oracle queries issued by `M^O` during `t` steps from `cfg`. -/
def queriesOf (M : OracleDTM) (O : Oracle) : Nat → OracleConfig M → List Bitstring
  | 0, _ => []
  | t + 1, cfg =>
    if cfg.state = M.accept ∨ cfg.state = M.reject then
      []
    else
      match M.transition cfg.state cfg.work.head with
      | OracleAction.step _ _ _ _ =>
        queriesOf M O t (stepOracle M O cfg)
      | OracleAction.query _ _ =>
        cfg.qBuf :: queriesOf M O t (stepOracle M O cfg)

theorem queriesOf_length_le (M : OracleDTM) (O : Oracle) (t : Nat) (cfg : OracleConfig M) :
    (queriesOf M O t cfg).length ≤ t := by
  induction t generalizing cfg with
  | zero => simp [queriesOf]
  | succ t ih =>
    simp only [queriesOf]
    split
    · simp
    · cases htr : M.transition cfg.state cfg.work.head with
      | step _ _ _ _ =>
        dsimp only
        have h := ih (stepOracle M O cfg)
        omega
      | query _ _ =>
        simp only [List.length_cons]
        have h := ih (stepOracle M O cfg)
        omega

theorem queriesOf_qlen_le (M : OracleDTM) (O : Oracle) (t : Nat) (cfg : OracleConfig M) :
    ∀ q ∈ queriesOf M O t cfg, q.length ≤ cfg.qBuf.length + t := by
  induction t generalizing cfg with
  | zero =>
    intro q hq
    simp [queriesOf] at hq
  | succ t ih =>
    intro q hq
    simp only [queriesOf] at hq
    split at hq
    · simp at hq
    · rename_i hnot
      cases htr : M.transition cfg.state cfg.work.head with
      | step next write dir qWrite =>
        rw [htr] at hq
        have hstep : (stepOracle M O cfg).qBuf.length ≤ cfg.qBuf.length + 1 := by
          simp only [stepOracle, hnot, ↓reduceIte, htr]
          cases qWrite with
          | none => dsimp only; omega
          | some b => simp
        have h := ih (stepOracle M O cfg) q hq
        omega
      | query onTrue onFalse =>
        rw [htr] at hq
        simp only [List.mem_cons] at hq
        cases hq with
        | inl heq =>
          rw [heq]
          omega
        | inr hmem =>
          have hstep : (stepOracle M O cfg).qBuf.length = 0 := by
            simp [stepOracle, hnot, htr]
          have h := ih (stepOracle M O cfg) q hmem
          omega

theorem runOracle_agree (M : OracleDTM) (O1 O2 : Oracle) (t : Nat) (cfg : OracleConfig M)
    (hagree : ∀ q ∈ queriesOf M O1 t cfg, O1 q = O2 q) :
    runOracle M O2 t cfg = runOracle M O1 t cfg := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih =>
    simp only [runOracle]
    by_cases hh : cfg.state = M.accept ∨ cfg.state = M.reject
    · rw [stepOracle_halted M O2 cfg hh, stepOracle_halted M O1 cfg hh]
      rw [runOracle_halted M O2 t cfg hh, runOracle_halted M O1 t cfg hh]
    · cases htr : M.transition cfg.state cfg.work.head with
      | step next write dir qWrite =>
        have hstep : stepOracle M O2 cfg = stepOracle M O1 cfg := by
          simp [stepOracle, hh, htr]
        rw [hstep]
        apply ih
        intro q hq
        apply hagree q
        simp [queriesOf, hh, htr, hq]
      | query onTrue onFalse =>
        have hq0 : cfg.qBuf ∈ queriesOf M O1 (t + 1) cfg := by
          simp [queriesOf, hh, htr]
        have ho : O1 cfg.qBuf = O2 cfg.qBuf := hagree cfg.qBuf hq0
        have hstep : stepOracle M O2 cfg = stepOracle M O1 cfg := by
          simp [stepOracle, hh, htr, ho]
        rw [hstep]
        apply ih
        intro q hq
        apply hagree q
        simp [queriesOf, hh, htr, hq]

/-! ## Section 2: Explicit Enumeration of Oracle DTMs -/

/-- 2-adic pairing `pairNat a b = 2^a * (2*b + 1) - 1`. -/
def pairNat (a b : Nat) : Nat := (2 ^ a) * (2 * b + 1) - 1

/-- Auxiliary unpairing on positive naturals. -/
def unpairAux (n : Nat) : Nat × Nat :=
  if h : n = 0 then (0, 0)
  else if n % 2 = 0 then
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let (a, b) := unpairAux (n / 2)
    (a + 1, b)
  else
    (0, n / 2)

/-- Inverse of `pairNat`. -/
def unpairNat (n : Nat) : Nat × Nat := unpairAux (n + 1)

theorem unpairAux_pow2_mul_odd (a b : Nat) :
    unpairAux ((2 ^ a) * (2 * b + 1)) = (a, b) := by
  induction a with
  | zero =>
    unfold unpairAux
    have hne : 2 ^ 0 * (2 * b + 1) ≠ 0 := by omega
    have hmod : (2 ^ 0 * (2 * b + 1)) % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
    have hdiv : 2 ^ 0 * (2 * b + 1) / 2 = b := by omega
    rw [hdiv]
  | succ a ih =>
    conv => lhs; unfold unpairAux
    have hmul2 : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hpos : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
    have hne : 2 ^ (a + 1) * (2 * b + 1) ≠ 0 := by rw [hmul2]; omega
    have hmod : (2 ^ (a + 1) * (2 * b + 1)) % 2 = 0 := by rw [hmul2]; omega
    have hdiv : 2 ^ (a + 1) * (2 * b + 1) / 2 = 2 ^ a * (2 * b + 1) := by rw [hmul2]; omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte, hdiv, ih]

theorem unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  have hpos : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  have hadd : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [hadd]
  exact unpairAux_pow2_mul_odd a b

theorem unpairAux_snd_lt (n : Nat) (h : 0 < n) : (unpairAux n).2 < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold unpairAux
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    split
    · have hlt : n / 2 < n := Nat.div_lt_self h (by decide)
      have hpos : 0 < n / 2 := by omega
      have hsub := ih (n / 2) hlt hpos
      omega
    · omega

theorem unpairNat_snd_le (n : Nat) : (unpairNat n).2 ≤ n := by
  have h := unpairAux_snd_lt (n + 1) (by omega)
  unfold unpairNat
  omega

/-- Encode a list of naturals as a single natural number. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => pairNat a (encodeNatList as) + 1

/-- Decode a natural number into a list of naturals. -/
def decodeNatList : Nat → List Nat
  | 0 => []
  | n + 1 =>
    have : (unpairNat n).2 < n + 1 := Nat.lt_succ_of_le (unpairNat_snd_le n)
    (unpairNat n).1 :: decodeNatList (unpairNat n).2

theorem decodeNatList_encodeNatList (l : List Nat) :
    decodeNatList (encodeNatList l) = l := by
  induction l with
  | nil => simp [encodeNatList, decodeNatList]
  | cons a as ih =>
    simp only [encodeNatList, decodeNatList, unpairNat_pairNat, ih]

private def symToNat : TapeSymbol → Nat
  | TapeSymbol.blank => 0
  | TapeSymbol.bit false => 1
  | TapeSymbol.bit true => 2

private def natToSym : Nat → TapeSymbol
  | 0 => TapeSymbol.blank
  | 1 => TapeSymbol.bit false
  | _ => TapeSymbol.bit true

private theorem natToSym_symToNat (s : TapeSymbol) : natToSym (symToNat s) = s := by
  cases s with
  | blank => rfl
  | bit b => cases b <;> rfl

private def moveToNat : Move → Nat
  | Move.left => 0
  | Move.stay => 1
  | Move.right => 2

private def natToMove : Nat → Move
  | 0 => Move.left
  | 1 => Move.stay
  | _ => Move.right

private theorem natToMove_moveToNat (m : Move) : natToMove (moveToNat m) = m := by
  cases m <;> rfl

private def qWriteToNat : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def natToQWrite : Nat → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem natToQWrite_qWriteToNat (q : Option Bool) : natToQWrite (qWriteToNat q) = q := by
  cases q with
  | none => rfl
  | some b => cases b <;> rfl

private def actionToNat {k : Nat} : OracleAction k → Nat
  | OracleAction.step next write dir qWrite =>
    pairNat 0 (pairNat next.val (pairNat (symToNat write) (pairNat (moveToNat dir) (qWriteToNat qWrite))))
  | OracleAction.query onTrue onFalse =>
    pairNat 1 (pairNat onTrue.val onFalse.val)

private def natToAction (k : Nat) (hk : 0 < k) (code : Nat) : OracleAction k :=
  let (tag, payload) := unpairNat code
  if tag = 0 then
    let (n1, r1) := unpairNat payload
    let (w, r2) := unpairNat r1
    let (d, q) := unpairNat r2
    OracleAction.step ⟨n1 % k, Nat.mod_lt n1 hk⟩ (natToSym w) (natToMove d) (natToQWrite q)
  else
    let (t1, f1) := unpairNat payload
    OracleAction.query ⟨t1 % k, Nat.mod_lt t1 hk⟩ ⟨f1 % k, Nat.mod_lt f1 hk⟩

private theorem natToAction_actionToNat {k : Nat} (hk : 0 < k) (a : OracleAction k) :
    natToAction k hk (actionToNat a) = a := by
  cases a with
  | step next write dir qWrite =>
    simp only [actionToNat, natToAction, unpairNat_pairNat, ↓reduceIte,
      Nat.mod_eq_of_lt next.isLt, natToSym_symToNat, natToMove_moveToNat, natToQWrite_qWriteToNat]
  | query onTrue onFalse =>
    simp only [actionToNat, natToAction, unpairNat_pairNat, Nat.one_ne_zero, ↓reduceIte,
      Nat.mod_eq_of_lt onTrue.isLt, Nat.mod_eq_of_lt onFalse.isLt]

/-- Default trivial 2-state Oracle DTM used as fallback when decoding malformed codes. -/
def defaultOracleDTM : OracleDTM where
  numStates := 2
  start := ⟨1, by decide⟩
  accept := ⟨0, by decide⟩
  reject := ⟨1, by decide⟩
  accept_ne_reject := by decide
  transition := fun s _ => OracleAction.step s TapeSymbol.blank Move.stay none

/-- Encode an `OracleDTM` as a natural number. -/
def encodeOracleDTM (M : OracleDTM) : Nat :=
  let rows : List Nat :=
    (List.range M.numStates).flatMap fun i =>
      if hi : i < M.numStates then
        [ actionToNat (M.transition ⟨i, hi⟩ TapeSymbol.blank),
          actionToNat (M.transition ⟨i, hi⟩ (TapeSymbol.bit false)),
          actionToNat (M.transition ⟨i, hi⟩ (TapeSymbol.bit true)) ]
      else []
  pairNat M.numStates
    (pairNat M.start.val
      (pairNat M.accept.val
        (pairNat M.reject.val (encodeNatList rows))))

/-- Decode a natural number into an `OracleDTM` (returning `defaultOracleDTM` on invalid codes). -/
def decodeOracleDTM (code : Nat) : OracleDTM :=
  let (k, r1) := unpairNat code
  let (st, r2) := unpairNat r1
  let (ac, r3) := unpairNat r2
  let (rj, r4) := unpairNat r3
  let table := decodeNatList r4
  if h : st < k ∧ ac < k ∧ rj < k ∧ ac ≠ rj then
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
    { numStates := k
      start := ⟨st, h.1⟩
      accept := ⟨ac, h.2.1⟩
      reject := ⟨rj, h.2.2.1⟩
      accept_ne_reject := fun heq => h.2.2.2 (congrArg Fin.val heq)
      transition := fun s sym =>
        natToAction k hk (table.getD (3 * s.val + symToNat sym) 0) }
  else
    defaultOracleDTM

private theorem flatMap_range_getD {α : Type} (n : Nat) (f : Nat → List α)
    (hlen : ∀ i < n, (f i).length = 3) (d : α) (i j : Nat) (hi : i < n) (hj : j < 3) :
    ((List.range n).flatMap f).getD (3 * i + j) d = (f i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hprefix : ((List.range n).flatMap f).length = 3 * n := by
      have hlen' : ∀ k < n, (f k).length = 3 := fun k hk => hlen k (Nat.lt_succ_of_lt hk)
      clear ih hi hj hlen
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have hm1 : ((List.range m).flatMap f).length = 3 * m :=
          ihm (fun k hk => hlen' k (Nat.lt_succ_of_lt hk))
        have hm2 : (f m).length = 3 := hlen' m (Nat.lt_succ_self m)
        omega
    by_cases hlt : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]
      exact ih (fun k hk => hlen k (Nat.lt_succ_of_lt hk)) hlt
    · have heq : i = n := by omega
      subst heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      have hidx : 3 * i + j - ((List.range i).flatMap f).length = j := by omega
      rw [hidx, ← List.getD_eq_getElem?_getD]

theorem decodeOracleDTM_encodeOracleDTM (M : OracleDTM) :
    decodeOracleDTM (encodeOracleDTM M) = M := by
  cases M with
  | mk numStates start accept reject accept_ne_reject transition =>
    unfold decodeOracleDTM encodeOracleDTM
    have hcond : start.val < numStates ∧ accept.val < numStates ∧
        reject.val < numStates ∧ accept.val ≠ reject.val :=
      ⟨start.isLt, accept.isLt, reject.isLt, fun h => accept_ne_reject (Fin.ext h)⟩
    rw [unpairNat_pairNat]; dsimp only
    rw [unpairNat_pairNat]; dsimp only
    rw [unpairNat_pairNat]; dsimp only
    rw [unpairNat_pairNat]; dsimp only
    rw [decodeNatList_encodeNatList]
    split
    · congr 1
      funext s sym
      let f : Nat → List Nat := fun i =>
        if hi : i < numStates then
          [ actionToNat (transition ⟨i, hi⟩ TapeSymbol.blank),
            actionToNat (transition ⟨i, hi⟩ (TapeSymbol.bit false)),
            actionToNat (transition ⟨i, hi⟩ (TapeSymbol.bit true)) ]
        else []
      have hlen : ∀ i < numStates, (f i).length = 3 := by
        intro i hi
        simp [f, hi]
      have hsym : symToNat sym < 3 := by
        cases sym with
        | blank => decide
        | bit b => cases b <;> decide
      have hget := flatMap_range_getD numStates f hlen 0 s.val (symToNat sym) s.isLt hsym
      change natToAction numStates _ (((List.range numStates).flatMap f).getD (3 * s.val + symToNat sym) 0) =
        transition s sym
      rw [hget]
      have hval : (f s.val).getD (symToNat sym) 0 = actionToNat (transition s sym) := by
        simp only [f, s.isLt, ↓reduceDIte]
        cases sym with
        | blank => rfl
        | bit b => cases b <;> rfl
      rw [hval]
      exact natToAction_actionToNat _ _
    · exact absurd hcond ‹_›

/-- Surjective enumeration of all triples `(M : OracleDTM, c : Nat, d : Nat)`. -/
def enumTriple (s : Nat) : OracleDTM × Nat × Nat :=
  let (code, r) := unpairNat s
  let (c, d) := unpairNat r
  (decodeOracleDTM code, c, d)

theorem enumTriple_surj (M : OracleDTM) (c d : Nat) :
    ∃ s : Nat, enumTriple s = (M, c, d) := by
  refine ⟨pairNat (encodeOracleDTM M) (pairNat c d), ?_⟩
  simp [enumTriple, unpairNat_pairNat, decodeOracleDTM_encodeOracleDTM]

/-! ## Section 3: Baker–Gill–Solovay Separation (`∃ O, ¬ PEqNPOracle O`) -/

/-- The classic Baker–Gill–Solovay unary-length language relative to oracle `O`:
`x ∈ L_O` iff there exists a string of the same length as `x` accepted by `O`. -/
def bgsLang (O : Oracle) : DecisionLanguage :=
  fun x => ∃ y : Bitstring, y.length = x.length ∧ O y = true

/-! ### 3.1: Polynomial-time NP^O verifier for `bgsLang O` -/

private def stP1Read0   : Fin 15 := ⟨0, by decide⟩
private def stP1Read1F  : Fin 15 := ⟨1, by decide⟩
private def stP1Read1T  : Fin 15 := ⟨2, by decide⟩
private def stCopyW     : Fin 15 := ⟨3, by decide⟩
private def stQuery     : Fin 15 := ⟨4, by decide⟩
private def stRewind    : Fin 15 := ⟨5, by decide⟩
private def stChk0      : Fin 15 := ⟨6, by decide⟩
private def stChk1F     : Fin 15 := ⟨7, by decide⟩
private def stChk1T     : Fin 15 := ⟨8, by decide⟩
private def stChkDelim  : Fin 15 := ⟨9, by decide⟩
private def stGoEnd     : Fin 15 := ⟨10, by decide⟩
private def stEraseLast : Fin 15 := ⟨11, by decide⟩
private def stGoStart   : Fin 15 := ⟨12, by decide⟩
private def stAccept    : Fin 15 := ⟨13, by decide⟩
private def stReject    : Fin 15 := ⟨14, by decide⟩

private def bgsTrans (s : Fin 15) (sym : TapeSymbol) : OracleAction 15 :=
  match s.val, sym with
  | 0, TapeSymbol.bit false => OracleAction.step stP1Read1F sym Move.right none
  | 0, TapeSymbol.bit true  => OracleAction.step stP1Read1T sym Move.right none
  | 0, TapeSymbol.blank     => OracleAction.step stReject sym Move.stay none
  | 1, TapeSymbol.bit false => OracleAction.step stP1Read0 sym Move.right none
  | 1, TapeSymbol.bit true  => OracleAction.step stCopyW sym Move.right none
  | 1, TapeSymbol.blank     => OracleAction.step stReject sym Move.stay none
  | 2, TapeSymbol.bit true  => OracleAction.step stP1Read0 sym Move.right none
  | 2, _                    => OracleAction.step stReject sym Move.stay none
  | 3, TapeSymbol.bit b     => OracleAction.step stCopyW sym Move.right (some b)
  | 3, TapeSymbol.blank     => OracleAction.step stQuery sym Move.left none
  | 4, _                    => OracleAction.query stRewind stReject
  | 5, TapeSymbol.bit _     => OracleAction.step stRewind sym Move.left none
  | 5, TapeSymbol.blank     => OracleAction.step stChk0 sym Move.right none
  | 6, TapeSymbol.bit false => OracleAction.step stChk1F TapeSymbol.blank Move.right none
  | 6, TapeSymbol.bit true  => OracleAction.step stChk1T TapeSymbol.blank Move.right none
  | 6, TapeSymbol.blank     => OracleAction.step stReject sym Move.stay none
  | 7, TapeSymbol.bit false => OracleAction.step stGoEnd TapeSymbol.blank Move.right none
  | 7, TapeSymbol.bit true  => OracleAction.step stChkDelim TapeSymbol.blank Move.right none
  | 7, TapeSymbol.blank     => OracleAction.step stReject sym Move.stay none
  | 8, TapeSymbol.bit true  => OracleAction.step stGoEnd TapeSymbol.blank Move.right none
  | 8, _                    => OracleAction.step stReject sym Move.stay none
  | 9, TapeSymbol.blank     => OracleAction.step stAccept sym Move.stay none
  | 9, _                    => OracleAction.step stReject sym Move.stay none
  | 10, TapeSymbol.bit _    => OracleAction.step stGoEnd sym Move.right none
  | 10, TapeSymbol.blank    => OracleAction.step stEraseLast sym Move.left none
  | 11, TapeSymbol.bit _    => OracleAction.step stGoStart TapeSymbol.blank Move.left none
  | 11, TapeSymbol.blank    => OracleAction.step stReject sym Move.stay none
  | 12, TapeSymbol.bit _    => OracleAction.step stGoStart sym Move.left none
  | 12, TapeSymbol.blank    => OracleAction.step stChk0 sym Move.right none
  | _, _                    => OracleAction.step s sym Move.stay none

/-- 15-state Oracle DTM verifying `bgsLang O` on `encodePair x w`. -/
abbrev bgsVerifier : OracleDTM where
  numStates := 15
  start := stP1Read0
  accept := stAccept
  reject := stReject
  accept_ne_reject := by decide
  transition := bgsTrans

/-- Construct a tape focused at the head of `r` with `l` reversed to the left. -/
private def tapeAt (l : List TapeSymbol) (r : List TapeSymbol) : Tape :=
  match r with
  | [] => { left := l, head := TapeSymbol.blank, right := [] }
  | s :: rs => { left := l, head := s, right := rs }

/-- Right-side suffix begins with a blank (or is empty). -/
private def blankHead (r : List TapeSymbol) : Prop :=
  match r with
  | [] => True
  | s :: _ => s = TapeSymbol.blank

private theorem initTape_eq_tapeAt (bs : Bitstring) :
    initTape bs = tapeAt [] (bs.map TapeSymbol.bit) := by
  cases bs <;> rfl

private theorem bgs_accept_ne_reject : stAccept ≠ stReject := by decide
private theorem bgs_reject_ne_accept : stReject ≠ stAccept := by decide

private theorem encodePair_length (x w : Bitstring) :
    (encodePair x w).length = 2 * x.length + 2 + w.length := by
  induction x with
  | nil => simp [encodePair]; omega
  | cons b bs ih =>
    simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, List.length_append] at ih ⊢
    omega

private theorem encodePair_inj {x1 w1 x2 w2 : Bitstring}
    (h : encodePair x1 w1 = encodePair x2 w2) : x1 = x2 ∧ w1 = w2 := by
  induction x1 generalizing x2 with
  | nil =>
    cases x2 with
    | nil =>
      simp only [encodePair, List.flatMap_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at h
      exact ⟨rfl, h.2.2⟩
    | cons b2 bs2 =>
      simp only [encodePair, List.flatMap_nil, List.flatMap_cons, List.nil_append,
        List.cons_append, List.cons.injEq] at h
      rcases h with ⟨h1, h2, _⟩
      rw [← h1] at h2
      exact absurd h2 (by decide)
  | cons b1 bs1 ih =>
    cases x2 with
    | nil =>
      simp only [encodePair, List.flatMap_nil, List.flatMap_cons, List.nil_append,
        List.cons_append, List.cons.injEq] at h
      rcases h with ⟨h1, h2, _⟩
      rw [h1] at h2
      exact absurd h2 (by decide)
    | cons b2 bs2 =>
      simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      rcases h with ⟨h1, _, htail⟩
      have ⟨hx, hw⟩ := ih htail
      exact ⟨by rw [h1, hx], hw⟩

private def tapeLeftBits (l : Bitstring) (r : List TapeSymbol) : Tape :=
  match l with
  | [] => { left := [], head := TapeSymbol.blank, right := r }
  | b :: bs => { left := bs.map TapeSymbol.bit, head := TapeSymbol.bit b, right := r }

private def tapeLeftBitsWithBlanks (bs : Bitstring) (lBlanks r : List TapeSymbol) : Tape :=
  match bs with
  | [] => { left := lBlanks, head := TapeSymbol.blank, right := r }
  | b :: ts => { left := ts.map TapeSymbol.bit ++ (TapeSymbol.blank :: lBlanks),
                 head := TapeSymbol.bit b, right := r }

private theorem bgs_p1_scanX (O : Oracle) (x : Bitstring) (l : List TapeSymbol)
    (rest : List TapeSymbol) (q : Bitstring) :
    runOracle bgsVerifier O (2 * x.length)
      { state := stP1Read0
        work := tapeAt l ((x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]) ++ rest)
        qBuf := q } =
    { state := stP1Read0
      work := tapeAt ((x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]).reverse ++ l) rest
      qBuf := q } := by
  induction x generalizing l with
  | nil => simp [runOracle]
  | cons b bs ih =>
    have hlen : 2 * (b :: bs).length = 2 + 2 * bs.length := by simp; omega
    rw [hlen, runOracle_add]
    have h2 : runOracle bgsVerifier O 2
        { state := stP1Read0
          work := tapeAt l (TapeSymbol.bit b :: TapeSymbol.bit b ::
            ((bs.flatMap fun c => [TapeSymbol.bit c, TapeSymbol.bit c]) ++ rest))
          qBuf := q } =
        { state := stP1Read0
          work := tapeAt (TapeSymbol.bit b :: TapeSymbol.bit b :: l)
            ((bs.flatMap fun c => [TapeSymbol.bit c, TapeSymbol.bit c]) ++ rest)
          qBuf := q } := by
      cases b <;> cases bs <;> cases rest <;> rfl
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [h2]
    have hih := ih (TapeSymbol.bit b :: TapeSymbol.bit b :: l)
    rw [hih]
    simp [List.reverse_cons, List.append_assoc]

private theorem bgs_p1_copyW (O : Oracle) (w : Bitstring) (l : List TapeSymbol) (q : Bitstring) :
    runOracle bgsVerifier O w.length
      { state := stCopyW
        work := tapeAt l (w.map TapeSymbol.bit)
        qBuf := q } =
    { state := stCopyW
      work := { left := (w.map TapeSymbol.bit).reverse ++ l, head := TapeSymbol.blank, right := [] }
      qBuf := q ++ w } := by
  induction w generalizing l q with
  | nil => simp [runOracle, tapeAt]
  | cons b bs ih =>
    have hlen : (b :: bs).length = 1 + bs.length := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle bgsVerifier O 1
        { state := stCopyW
          work := tapeAt l ((b :: bs).map TapeSymbol.bit)
          qBuf := q } =
        { state := stCopyW
          work := tapeAt (TapeSymbol.bit b :: l) (bs.map TapeSymbol.bit)
          qBuf := q ++ [b] } := by
      cases bs <;> rfl
    rw [h1]
    have hih := ih (TapeSymbol.bit b :: l) (q ++ [b])
    rw [hih]
    simp [List.reverse_cons, List.append_assoc]

private theorem bgs_p1_rewind (O : Oracle) (l : Bitstring) (r : List TapeSymbol) :
    runOracle bgsVerifier O (l.length + 1)
      { state := stRewind
        work := tapeLeftBits l r
        qBuf := [] } =
    { state := stChk0
      work := tapeAt [TapeSymbol.blank] (l.reverse.map TapeSymbol.bit ++ r)
      qBuf := [] } := by
  induction l generalizing r with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.map_nil, List.nil_append, tapeLeftBits]
    cases r <;> rfl
  | cons b bs ih =>
    have hlen : (b :: bs).length + 1 = 1 + (bs.length + 1) := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle bgsVerifier O 1
        { state := stRewind
          work := tapeLeftBits (b :: bs) r
          qBuf := [] } =
        { state := stRewind
          work := tapeLeftBits bs (TapeSymbol.bit b :: r)
          qBuf := [] } := by
      cases bs <;> rfl
    rw [h1]
    have hih := ih (TapeSymbol.bit b :: r)
    rw [hih]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem bgs_p2_goEnd (O : Oracle) (bs : Bitstring) (l rBlanks : List TapeSymbol)
    (hr : blankHead rBlanks) :
    runOracle bgsVerifier O bs.length
      { state := stGoEnd
        work := tapeAt l (bs.map TapeSymbol.bit ++ rBlanks)
        qBuf := [] } =
    { state := stGoEnd
      work := { left := (bs.map TapeSymbol.bit).reverse ++ l,
                head := TapeSymbol.blank,
                right := rBlanks.tail }
      qBuf := [] } := by
  induction bs generalizing l with
  | nil =>
    cases rBlanks with
    | nil => rfl
    | cons s rs =>
      simp only [blankHead] at hr
      subst hr
      rfl
  | cons b ts ih =>
    have hlen : (b :: ts).length = 1 + ts.length := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle bgsVerifier O 1
        { state := stGoEnd
          work := tapeAt l (((b :: ts).map TapeSymbol.bit) ++ rBlanks)
          qBuf := [] } =
        { state := stGoEnd
          work := tapeAt (TapeSymbol.bit b :: l) (ts.map TapeSymbol.bit ++ rBlanks)
          qBuf := [] } := by
      cases ts with
      | nil =>
        cases rBlanks <;> rfl
      | cons c cs => rfl
    rw [h1]
    have hih := ih (TapeSymbol.bit b :: l)
    rw [hih]
    simp [List.reverse_cons, List.append_assoc]

private theorem bgs_p2_goStart (O : Oracle) (bs : Bitstring) (lBlanks : List TapeSymbol)
    (r : List TapeSymbol) :
    runOracle bgsVerifier O (bs.length + 1)
      { state := stGoStart
        work := tapeLeftBitsWithBlanks bs lBlanks r
        qBuf := [] } =
    { state := stChk0
      work := tapeAt (TapeSymbol.blank :: lBlanks) (bs.reverse.map TapeSymbol.bit ++ r)
      qBuf := [] } := by
  induction bs generalizing r with
  | nil =>
    cases r <;> rfl
  | cons b ts ih =>
    have hlen : (b :: ts).length + 1 = 1 + (ts.length + 1) := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle bgsVerifier O 1
        { state := stGoStart
          work := tapeLeftBitsWithBlanks (b :: ts) lBlanks r
          qBuf := [] } =
        { state := stGoStart
          work := tapeLeftBitsWithBlanks ts lBlanks (TapeSymbol.bit b :: r)
          qBuf := [] } := by
      cases ts <;> rfl
    rw [h1]
    have hih := ih (TapeSymbol.bit b :: r)
    rw [hih]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

private theorem bgs_p2_spec (O : Oracle) (bs : Bitstring) (lBlanks rBlanks : List TapeSymbol)
    (hr : blankHead rBlanks) :
    ∃ t ≤ (bs.length + 2) * (bs.length + 2),
      let res := runOracle bgsVerifier O t
        { state := stChk0
          work := tapeAt lBlanks (bs.map TapeSymbol.bit ++ rBlanks)
          qBuf := [] }
      (res.state = stAccept ∨ res.state = stReject) ∧
      (res.state = stAccept ↔
        ∃ x w : Bitstring, x.length = w.length ∧ bs = encodePair x w) := by
  induction hlen : bs.length using Nat.strongRecOn generalizing bs lBlanks rBlanks with
  | ind m ih =>
    cases bs with
    | nil =>
      have h1 : (runOracle bgsVerifier O 1
          { state := stChk0
            work := tapeAt lBlanks (([] : Bitstring).map TapeSymbol.bit ++ rBlanks)
            qBuf := [] }).state = stReject := by
        cases rBlanks with
        | nil => rfl
        | cons s rs =>
          simp only [blankHead] at hr
          subst hr
          rfl
      refine ⟨1, by rw [← hlen]; decide, Or.inr h1, ?_⟩
      constructor
      · intro h; rw [h1] at h; exact absurd h bgs_reject_ne_accept
      · rintro ⟨x, w, _, h⟩
        have hlen2 := encodePair_length x w
        rw [← h] at hlen2
        simp at hlen2
        omega
    | cons b0 rest0 =>
      cases rest0 with
      | nil =>
        have h2 : (runOracle bgsVerifier O 2
            { state := stChk0
              work := tapeAt lBlanks (([b0] : Bitstring).map TapeSymbol.bit ++ rBlanks)
              qBuf := [] }).state = stReject := by
          cases b0 <;> cases rBlanks with
          | nil => rfl
          | cons s rs =>
            simp only [blankHead] at hr
            subst hr
            rfl
        refine ⟨2, by rw [← hlen]; simp, Or.inr h2, ?_⟩
        constructor
        · intro h; rw [h2] at h; exact absurd h bgs_reject_ne_accept
        · rintro ⟨x, w, _, h⟩
          have hlen2 := encodePair_length x w
          rw [← h] at hlen2
          simp at hlen2
          omega
      | cons b1 rest1 =>
        by_cases hdel : b0 = false ∧ b1 = true
        · rcases hdel with ⟨rfl, rfl⟩
          cases rest1 with
          | nil =>
            have h3 : (runOracle bgsVerifier O 3
                { state := stChk0
                  work := tapeAt lBlanks (([false, true] : Bitstring).map TapeSymbol.bit ++ rBlanks)
                  qBuf := [] }).state = stAccept := by
              cases rBlanks with
              | nil => rfl
              | cons s rs =>
                simp only [blankHead] at hr
                subst hr
                rfl
            refine ⟨3, by rw [← hlen]; decide, Or.inl h3, ?_⟩
            constructor
            · intro _; exact ⟨[], [], rfl, rfl⟩
            · intro _; exact h3
          | cons b2 rest2 =>
            have h3 : (runOracle bgsVerifier O 3
                { state := stChk0
                  work := tapeAt lBlanks ((false :: true :: b2 :: rest2).map TapeSymbol.bit ++ rBlanks)
                  qBuf := [] }).state = stReject := by
              rfl
            have h3le : 3 ≤ (m + 2) * (m + 2) := by
              have : 2 * 2 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
              omega
            refine ⟨3, h3le, Or.inr h3, ?_⟩
            constructor
            · intro h; rw [h3] at h; exact absurd h bgs_reject_ne_accept
            · rintro ⟨x, w, hxw, h⟩
              cases x with
              | nil =>
                simp [encodePair] at h
                cases w with
                | nil => simp at h
                | cons _ _ => simp at hxw
              | cons x0 xs =>
                simp [encodePair] at h
                rcases h with ⟨h1, h2, _⟩
                rw [h1] at h2
                exact absurd h2 (by decide)
        · by_cases heq : b0 = b1
          · subst heq
            cases hrev : rest1.reverse with
            | nil =>
              have hrest : rest1 = [] := List.reverse_eq_nil_iff.mp hrev
              subst hrest
              have h4 : (runOracle bgsVerifier O 4
                  { state := stChk0
                    work := tapeAt lBlanks (([b0, b0] : Bitstring).map TapeSymbol.bit ++ rBlanks)
                    qBuf := [] }).state = stReject := by
                have h2a : runOracle bgsVerifier O 2
                    { state := stChk0
                      work := tapeAt lBlanks (([b0, b0] : Bitstring).map TapeSymbol.bit ++ rBlanks)
                      qBuf := [] } =
                    { state := stGoEnd
                      work := tapeAt (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks) rBlanks
                      qBuf := [] } := by
                  cases b0 <;> cases rBlanks <;> rfl
                have h2b : (runOracle bgsVerifier O 2
                    { state := stGoEnd
                      work := tapeAt (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks) rBlanks
                      qBuf := [] }).state = stReject := by
                  cases rBlanks with
                  | nil => rfl
                  | cons s rs =>
                    simp only [blankHead] at hr
                    subst hr
                    rfl
                rw [show (4 : Nat) = 2 + 2 from rfl, runOracle_add, h2a]
                exact h2b
              refine ⟨4, by rw [← hlen]; simp, Or.inr h4, ?_⟩
              constructor
              · intro h; rw [h4] at h; exact absurd h bgs_reject_ne_accept
              · rintro ⟨x, w, _, h⟩
                cases x with
                | nil =>
                  simp [encodePair] at h
                  rcases h with ⟨h1, h2, _⟩
                  rw [h1] at h2
                  exact absurd h2 (by decide)
                | cons x0 xs =>
                  have hlen4 := encodePair_length (x0 :: xs) w
                  rw [← h] at hlen4
                  simp at hlen4
                  omega
            | cons lastBit midRev =>
              have hrest : rest1 = midRev.reverse ++ [lastBit] := by
                have := congrArg List.reverse hrev
                simpa [List.reverse_reverse] using this
              let mid := midRev.reverse
              have hrestLen : rest1.length = mid.length + 1 := by
                rw [hrest]; simp [mid]
              have hmidLen : mid.length < m := by
                have : (b0 :: b0 :: rest1).length = mid.length + 3 := by
                  rw [hrest]; simp [mid]
                omega
              have hstep2 : runOracle bgsVerifier O 2
                  { state := stChk0
                    work := tapeAt lBlanks (((b0 :: b0 :: rest1).map TapeSymbol.bit) ++ rBlanks)
                    qBuf := [] } =
                  { state := stGoEnd
                    work := tapeAt (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks)
                      (rest1.map TapeSymbol.bit ++ rBlanks)
                    qBuf := [] } := by
                cases b0 <;> cases rest1 with
                | nil => have := congrArg List.length hrest; simp at this
                | cons _ _ => rfl
              have hgoEnd := bgs_p2_goEnd O rest1
                (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks) rBlanks hr
              have hrevMap : (rest1.map TapeSymbol.bit).reverse =
                  TapeSymbol.bit lastBit :: midRev.map TapeSymbol.bit := by
                rw [hrest, List.map_append, List.reverse_append]
                simp [mid]
              have herase : runOracle bgsVerifier O 2
                  { state := stGoEnd
                    work := { left := (rest1.map TapeSymbol.bit).reverse ++
                                (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks),
                              head := TapeSymbol.blank,
                              right := rBlanks.tail }
                    qBuf := [] } =
                  { state := stGoStart
                    work := tapeLeftBitsWithBlanks midRev (TapeSymbol.blank :: lBlanks)
                      (TapeSymbol.blank :: TapeSymbol.blank :: rBlanks.tail)
                    qBuf := [] } := by
                rw [hrevMap]
                cases midRev <;> rfl
              have hgoStart := bgs_p2_goStart O midRev (TapeSymbol.blank :: lBlanks)
                (TapeSymbol.blank :: TapeSymbol.blank :: rBlanks.tail)
              have hround : runOracle bgsVerifier O (2 + rest1.length + 2 + (midRev.length + 1))
                  { state := stChk0
                    work := tapeAt lBlanks (((b0 :: b0 :: rest1).map TapeSymbol.bit) ++ rBlanks)
                    qBuf := [] } =
                  { state := stChk0
                    work := tapeAt (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks)
                      (mid.map TapeSymbol.bit ++ (TapeSymbol.blank :: TapeSymbol.blank :: rBlanks.tail))
                    qBuf := [] } := by
                rw [runOracle_add bgsVerifier O _ (midRev.length + 1),
                    runOracle_add bgsVerifier O _ 2,
                    runOracle_add bgsVerifier O _ rest1.length,
                    hstep2, hgoEnd, herase, hgoStart]
              obtain ⟨tSub, htSub, hhaltSub, haccSub⟩ :=
                ih mid.length hmidLen mid (TapeSymbol.blank :: TapeSymbol.blank :: lBlanks)
                  (TapeSymbol.blank :: TapeSymbol.blank :: rBlanks.tail) rfl rfl
              refine ⟨(2 + rest1.length + 2 + (midRev.length + 1)) + tSub, ?_, ?_, ?_⟩
              · have hm : m = mid.length + 3 := by
                  rw [← hlen, hrest]; simp [mid]
                have hmr : midRev.length = mid.length := by simp [mid]
                have hle : (mid.length + 2) * (mid.length + 2) + (2 * mid.length + 6) ≤
                    (mid.length + 5) * (mid.length + 5) := by
                  have h1 : (mid.length + 5) * (mid.length + 5) =
                      (mid.length + 2) * (mid.length + 2) + 6 * mid.length + 21 := by
                    simp only [Nat.add_mul, Nat.mul_add]
                    omega
                  omega
                have h5 : mid.length + 3 + 2 = mid.length + 5 := by omega
                rw [hm, h5]
                omega
              · rw [runOracle_add, hround]
                exact hhaltSub
              · rw [runOracle_add, hround, haccSub]
                constructor
                · rintro ⟨x, w, hxw, hmidEq⟩
                  refine ⟨b0 :: x, w ++ [lastBit], ?_, ?_⟩
                  · simp [hxw]
                  · rw [hrest]
                    simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
                      List.append_assoc]
                    have hmidEq' : mid = (x.flatMap fun b => [b, b]) ++ false :: true :: w := by
                      simpa [encodePair, List.append_assoc] using hmidEq
                    change b0 :: b0 :: (mid ++ [lastBit]) = _
                    rw [hmidEq']
                    simp [List.append_assoc]
                · rintro ⟨x, w, hxw, hfull⟩
                  cases x with
                  | nil =>
                    simp [encodePair] at hfull
                    rcases hfull with ⟨h1, h2, _⟩
                    rw [h1] at h2
                    exact absurd h2 (by decide)
                  | cons x0 xs =>
                    have hwne : w ≠ [] := by
                      intro hw
                      rw [hw] at hxw
                      simp at hxw
                    cases hwrev : w.reverse with
                    | nil =>
                      exact absurd (List.reverse_eq_nil_iff.mp hwrev) hwne
                    | cons wLast wInitRev =>
                      have hwEq : w = wInitRev.reverse ++ [wLast] := by
                        have := congrArg List.reverse hwrev
                        simpa [List.reverse_reverse] using this
                      refine ⟨xs, wInitRev.reverse, ?_, ?_⟩
                      · rw [hwEq] at hxw
                        simp at hxw
                        simp only [List.length_reverse] at *
                        omega
                      · simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
                          List.append_assoc, List.cons.injEq] at hfull
                        rcases hfull with ⟨_, _, htail⟩
                        rw [hrest, hwEq] at htail
                        have htail' : mid ++ [lastBit] =
                            ((xs.flatMap fun b => [b, b]) ++ false :: true :: wInitRev.reverse) ++ [wLast] := by
                          simpa [mid, List.append_assoc] using htail
                        have hmidEq := List.append_inj_left' htail' rfl
                        simpa [encodePair, List.append_assoc] using hmidEq
          · have htf : b0 = true ∧ b1 = false := by
              cases b0 <;> cases b1 <;> simp_all
            rcases htf with ⟨rfl, rfl⟩
            have h2 : (runOracle bgsVerifier O 2
                { state := stChk0
                  work := tapeAt lBlanks (((true :: false :: rest1).map TapeSymbol.bit) ++ rBlanks)
                  qBuf := [] }).state = stReject := by
              rfl
            have h2le : 2 ≤ (m + 2) * (m + 2) := by
              have : 2 * 2 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
              omega
            refine ⟨2, h2le, Or.inr h2, ?_⟩
            constructor
            · intro h; rw [h2] at h; exact absurd h bgs_reject_ne_accept
            · rintro ⟨x, w, _, h⟩
              cases x with
              | nil => simp [encodePair] at h
              | cons x0 xs =>
                simp [encodePair] at h
                rcases h with ⟨h1, h2, _⟩
                rw [h1] at h2
                exact absurd h2 (by decide)

private theorem bgs_run_spec (O : Oracle) (x w : Bitstring) :
    let input := encodePair x w
    let T := 6 * (input.length ^ 2 + 1)
    oracleHaltsIn bgsVerifier O T input = true ∧
    (oracleAcceptsIn bgsVerifier O T input = true ↔ O w = true ∧ x.length = w.length) := by
  intro input T
  let n := input.length
  have hlenInput : n = 2 * x.length + 2 + w.length := encodePair_length x w
  have hinput : input.map TapeSymbol.bit =
      (x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]) ++
        [TapeSymbol.bit false, TapeSymbol.bit true] ++ w.map TapeSymbol.bit := by
    simp [input, encodePair, List.map_flatMap]
  have hp1a : runOracle bgsVerifier O (2 * x.length + 2 + w.length)
      (initOracleConfig bgsVerifier input) =
      { state := stCopyW
        work := { left := (w.map TapeSymbol.bit).reverse ++
                    TapeSymbol.bit true :: TapeSymbol.bit false ::
                    (x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]).reverse,
                  head := TapeSymbol.blank, right := [] }
        qBuf := w } := by
    unfold initOracleConfig
    rw [initTape_eq_tapeAt, hinput, List.append_assoc]
    rw [runOracle_add, runOracle_add]
    rw [bgs_p1_scanX O x [] ([TapeSymbol.bit false, TapeSymbol.bit true] ++ w.map TapeSymbol.bit) []]
    have hdelim : runOracle bgsVerifier O 2
        { state := stP1Read0
          work := tapeAt ((x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]).reverse ++ [])
            ([TapeSymbol.bit false, TapeSymbol.bit true] ++ w.map TapeSymbol.bit)
          qBuf := [] } =
        { state := stCopyW
          work := tapeAt (TapeSymbol.bit true :: TapeSymbol.bit false ::
            (x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]).reverse)
            (w.map TapeSymbol.bit)
          qBuf := [] } := by
      simp only [List.append_nil]
      cases w <;> rfl
    rw [hdelim, bgs_p1_copyW O w _ []]
    simp
  have hleftEq : (w.map TapeSymbol.bit).reverse ++
      TapeSymbol.bit true :: TapeSymbol.bit false ::
      (x.flatMap fun b => [TapeSymbol.bit b, TapeSymbol.bit b]).reverse =
      input.reverse.map TapeSymbol.bit := by
    have : (input.map TapeSymbol.bit).reverse = input.reverse.map TapeSymbol.bit := by
      rw [List.map_reverse]
    rw [← this, hinput, List.reverse_append, List.reverse_append]
    simp
  have hrevNe : input.reverse ≠ [] := by
    intro h
    have hnil := List.reverse_eq_nil_iff.mp h
    have hlen0 : n = 0 := by simp [n, hnil]
    omega
  cases hrev : input.reverse with
  | nil => exact absurd hrev hrevNe
  | cons lastB initRev =>
    have hstepQ : runOracle bgsVerifier O 2
        { state := stCopyW
          work := { left := input.reverse.map TapeSymbol.bit, head := TapeSymbol.blank, right := [] }
          qBuf := w } =
        { state := if O w then stRewind else stReject
          work := { left := initRev.map TapeSymbol.bit, head := TapeSymbol.bit lastB,
                    right := [TapeSymbol.blank] }
          qBuf := [] } := by
      rw [hrev]
      rfl
    by_cases hOw : O w = true
    · have hrew := bgs_p1_rewind O (lastB :: initRev) [TapeSymbol.blank]
      have hrevBack : (lastB :: initRev).reverse = input := by
        rw [← hrev, List.reverse_reverse]
      rw [hrevBack] at hrew
      have hlenRev : (lastB :: initRev).length = n := by
        rw [← hrev, List.length_reverse]
      obtain ⟨t2, ht2, hhalt2, hacc2⟩ := bgs_p2_spec O input [TapeSymbol.blank] [TapeSymbol.blank] rfl
      let tTotal := (2 * x.length + 2 + w.length) + 2 + ((lastB :: initRev).length + 1) + t2
      have htLe : tTotal ≤ T := by
        have hsq : (input.length + 2) * (input.length + 2) = input.length ^ 2 + 4 * input.length + 4 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
          omega
        have hn2 : input.length ≥ 2 := by dsimp only [n] at hlenInput; omega
        have hlin : 6 * input.length ≤ 3 * input.length ^ 2 := by
          have : input.length ^ 2 = input.length * input.length := by simp [Nat.pow_succ]
          rw [this]
          have : 2 * input.length ≤ input.length * input.length := Nat.mul_le_mul_right input.length hn2
          omega
        dsimp only [tTotal, T, n] at hlenInput hlenRev ⊢
        omega
      have hrun : runOracle bgsVerifier O tTotal (initOracleConfig bgsVerifier input) =
          runOracle bgsVerifier O t2
            { state := stChk0
              work := tapeAt [TapeSymbol.blank] (input.map TapeSymbol.bit ++ [TapeSymbol.blank])
              qBuf := [] } := by
        dsimp only [tTotal]
        rw [runOracle_add bgsVerifier O _ t2,
            runOracle_add bgsVerifier O _ ((lastB :: initRev).length + 1),
            runOracle_add bgsVerifier O _ 2,
            hp1a, hleftEq, hstepQ]
        simp only [hOw, ↓reduceIte]
        exact hrew ▸ rfl
      have hhTotal : oracleHaltsIn bgsVerifier O tTotal input = true := by
        unfold oracleHaltsIn
        rw [hrun]
        simp only [Bool.or_eq_true, beq_iff_eq]
        exact hhalt2
      have hmono := oracleHaltsIn_mono bgsVerifier O tTotal T input htLe hhTotal
      refine ⟨hmono.1, ?_⟩
      rw [hmono.2]
      unfold oracleAcceptsIn
      rw [hrun, beq_iff_eq]
      change (runOracle bgsVerifier O t2 _).state = stAccept ↔ _
      rw [hacc2]
      constructor
      · rintro ⟨x', w', hxw', heq⟩
        obtain ⟨rfl, rfl⟩ := encodePair_inj heq
        exact ⟨hOw, hxw'⟩
      · rintro ⟨_, hxw⟩
        exact ⟨x, w, hxw, rfl⟩
    · have hOwF : O w = false := Bool.eq_false_iff.mpr hOw
      let tTotal := (2 * x.length + 2 + w.length) + 2
      have htLe : tTotal ≤ T := by
        have hn2 : input.length ≥ 2 := by dsimp only [n] at hlenInput; omega
        have hlin : input.length ≤ input.length ^ 2 := by
          have : input.length ^ 2 = input.length * input.length := by simp [Nat.pow_succ]
          rw [this]
          have : 1 * input.length ≤ input.length * input.length := Nat.mul_le_mul_right input.length (by omega)
          omega
        dsimp only [tTotal, T, n] at hlenInput ⊢
        omega
      have hrun : runOracle bgsVerifier O tTotal (initOracleConfig bgsVerifier input) =
          { state := stReject
            work := { left := initRev.map TapeSymbol.bit, head := TapeSymbol.bit lastB,
                      right := [TapeSymbol.blank] }
            qBuf := [] } := by
        dsimp only [tTotal]
        rw [runOracle_add, hp1a, hleftEq, hstepQ]
        simp only [hOwF, Bool.false_eq_true, ↓reduceIte]
      have hhTotal : oracleHaltsIn bgsVerifier O tTotal input = true := by
        unfold oracleHaltsIn
        rw [hrun]
        simp [beq_self_eq_true]
      have hmono := oracleHaltsIn_mono bgsVerifier O tTotal T input htLe hhTotal
      refine ⟨hmono.1, ?_⟩
      rw [hmono.2]
      unfold oracleAcceptsIn
      rw [hrun, beq_iff_eq]
      change stReject = stAccept ↔ _
      constructor
      · intro h; exact absurd h bgs_reject_ne_accept
      · rintro ⟨h, _⟩; exact absurd h hOw

theorem bgsLang_inNPOracle (O : Oracle) : InNPOracle O (bgsLang O) := by
  refine ⟨bgsVerifier, 6, 2, 1, 1, ?_, ?_⟩
  · intro x w
    exact (bgs_run_spec O x w).1
  · intro x
    constructor
    · rintro ⟨w, hwx, hOw⟩
      refine ⟨w, by simp; omega, ?_⟩
      exact (bgs_run_spec O x w).2.mpr ⟨hOw, hwx.symm⟩
    · rintro ⟨w, _, hAcc⟩
      obtain ⟨hOw, hxw⟩ := (bgs_run_spec O x w).2.mp hAcc
      exact ⟨w, hxw.symm, hOw⟩

/-! ### 3.2: Explicit Pigeonhole & Exponential Growth -/

/-- All bitstrings of exact length `n`, in lexicographic order (length `2^n`, no duplicates). -/
def allBitstrings : Nat → List Bitstring
  | 0 => [[]]
  | n + 1 =>
    (allBitstrings n).map (false :: ·) ++ (allBitstrings n).map (true :: ·)

theorem allBitstrings_length (n : Nat) : (allBitstrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allBitstrings, ih, Nat.pow_succ]
    omega

theorem allBitstrings_mem_len (n : Nat) : ∀ y ∈ allBitstrings n, y.length = n := by
  induction n with
  | zero =>
    intro y hy
    simp [allBitstrings] at hy
    rw [hy]
    rfl
  | succ n ih =>
    intro y hy
    simp only [allBitstrings, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> simp [ih z hz]

theorem allBitstrings_nodup (n : Nat) : (allBitstrings n).Nodup := by
  induction n with
  | zero => simp [allBitstrings]
  | succ n ih =>
    simp only [allBitstrings, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp fun h heq => h (List.cons.inj heq).2)
    · exact List.pairwise_map.mpr (ih.imp fun h heq => h (List.cons.inj heq).2)
    · intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      simp at hab

/-- Pigeonhole principle on lists: if `A` has no duplicates and `B.length < A.length`,
there exists an element of `A` not in `B`. -/
private theorem exists_mem_not_mem {α : Type} [DecidableEq α] (A B : List α)
    (hnodup : A.Nodup) (hlt : B.length < A.length) :
    ∃ x ∈ A, x ∉ B := by
  induction A generalizing B with
  | nil => simp at hlt
  | cons a as ih =>
    by_cases ha : a ∈ B
    · have hnd : as.Nodup := (List.nodup_cons.mp hnodup).2
      have haNotAs : a ∉ as := (List.nodup_cons.mp hnodup).1
      -- Remove all occurrences of `a` from B; length strictly decreases
      let B' := B.filter (fun x => x != a)
      have hB'lt : B'.length < B.length := by
        clear ih hnodup hlt hnd haNotAs
        induction B with
        | nil => simp at ha
        | cons b bs ihb =>
          simp only [B', List.filter_cons]
          by_cases hba : b = a
          · subst hba
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hle : (bs.filter fun x => x != b).length ≤ bs.length := List.length_filter_le _ _
            omega
          · have hne : (b != a) = true := bne_iff_ne.mpr hba
            simp only [hne, ↓reduceIte, List.length_cons]
            have haBs : a ∈ bs := by
              simp only [List.mem_cons] at ha
              rcases ha with rfl | hmem
              · exact absurd rfl hba
              · exact hmem
            have hsub := ihb haBs
            omega
      have hlt' : B'.length < as.length := by
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨x, hxAs, hxNotB'⟩ := ih B' hnd hlt'
      refine ⟨x, List.mem_cons_of_mem a hxAs, ?_⟩
      intro hxB
      have hxNeA : x ≠ a := fun heq => haNotAs (heq ▸ hxAs)
      apply hxNotB'
      simp only [B', List.mem_filter, bne_iff_ne]
      exact ⟨hxB, hxNeA⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- Pick a concrete bitstring of length `n` not in `L`, given `L.length < 2^n`. -/
def pickFreshBitstring (n : Nat) (L : List Bitstring) : Bitstring :=
  match (allBitstrings n).find? (fun y => !(L.contains y)) with
  | some y => y
  | none => List.replicate n false

theorem pickFreshBitstring_spec (n : Nat) (L : List Bitstring) (hlt : L.length < 2 ^ n) :
    (pickFreshBitstring n L).length = n ∧ pickFreshBitstring n L ∉ L := by
  have hex : ∃ y ∈ allBitstrings n, y ∉ L :=
    exists_mem_not_mem (allBitstrings n) L (allBitstrings_nodup n)
      (by rw [allBitstrings_length]; exact hlt)
  unfold pickFreshBitstring
  cases hfind : (allBitstrings n).find? (fun y => !(L.contains y)) with
  | none =>
    exfalso
    rcases hex with ⟨y, hyMem, hyNot⟩
    have hnone := List.find?_eq_none.mp hfind y hyMem
    have hyIn : L.contains y = true := by
      cases hc : L.contains y with
      | true => rfl
      | false =>
        exfalso
        exact hnone (by rw [hc]; rfl)
    exact hyNot (List.contains_iff_mem.mp hyIn)
  | some y =>
    have hmem : y ∈ allBitstrings n := List.mem_of_find?_eq_some hfind
    have hpred : (!(L.contains y)) = true := List.find?_some (p := fun y => !(L.contains y)) hfind
    have hyNot : y ∉ L := by
      intro hIn
      have hc : L.contains y = true := List.contains_iff_mem.mpr hIn
      rw [hc] at hpred
      exact absurd hpred (by decide)
    exact ⟨allBitstrings_mem_len n y hmem, hyNot⟩

/-- Elementary growth lemma: `m^2 + 4*m < 2^(m + 3)` for all `m ≥ 3`. -/
private theorem quad_lt_pow2 (m : Nat) (hm : 3 ≤ m) : m * m + 4 * m < 2 ^ (m + 3) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h3 : m < 3
    · have : m = 2 := by omega
      subst this
      decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by
        have : m + 1 + 3 = (m + 3) + 1 := by omega
        rw [this, Nat.pow_succ]
        omega
      rw [hpow]
      have hstep : (m + 1) * (m + 1) + 4 * (m + 1) ≤ 2 * (m * m + 4 * m) := by
        have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega
        have h2 : 3 * 3 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega

/-- Explicit fresh length `freshLen B c d` satisfying `B ≤ n` and `c * (n^d + 1) < 2^n`. -/
def freshLen (B c d : Nat) : Nat := 2 ^ (B + c + d + 6)

theorem freshLen_spec (B c d : Nat) :
    B ≤ freshLen B c d ∧ c * ((freshLen B c d) ^ d + 1) < 2 ^ (freshLen B c d) := by
  let m := B + c + d + 3
  let k := m + 3
  have hkEq : freshLen B c d = 2 ^ k := by
    simp only [freshLen, k, m]
  rw [hkEq]
  have hltPow : ∀ a : Nat, a < 2 ^ a := by
    intro a
    induction a with
    | zero => decide
    | succ a iha =>
      rw [Nat.pow_succ]
      omega
  constructor
  · have hBk : B < k := by omega
    have hk2 : k < 2 ^ k := hltPow k
    omega
  · have hquad : m * m + 4 * m < 2 ^ k := quad_lt_pow2 m (by omega)
    have hkd : k * d + c + 1 < 2 ^ k := by
      have h1 : k * d ≤ (m + 3) * m := Nat.mul_le_mul_left k (by omega)
      have h2 : (m + 3) * m = m * m + 3 * m := Nat.add_mul m 3 m
      omega
    have hpowMul : (2 ^ k) ^ d = 2 ^ (k * d) := (Nat.pow_mul 2 k d).symm
    rw [hpowMul]
    have hpos : 1 ≤ 2 ^ (k * d) := Nat.two_pow_pos (k * d)
    have h2c : 2 * c ≤ 2 ^ (c + 1) := by
      have hc : c ≤ 2 ^ c := Nat.le_of_lt (hltPow c)
      rw [Nat.pow_succ]
      omega
    have hstep1 : c * (2 ^ (k * d) + 1) ≤ c * (2 * 2 ^ (k * d)) :=
      Nat.mul_le_mul_left c (by omega)
    have hstep2 : c * (2 * 2 ^ (k * d)) = (2 * c) * 2 ^ (k * d) := by
      have : c * 2 = 2 * c := Nat.mul_comm c 2
      rw [← Nat.mul_assoc, this]
    have hstep3 : (2 * c) * 2 ^ (k * d) ≤ 2 ^ (c + 1) * 2 ^ (k * d) :=
      Nat.mul_le_mul_right (2 ^ (k * d)) h2c
    have hstep4 : 2 ^ (c + 1) * 2 ^ (k * d) = 2 ^ (k * d + c + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hstep5 : 2 ^ (k * d + c + 1) < 2 ^ (2 ^ k) :=
      Nat.pow_lt_pow_right (by decide) hkd
    omega

/-! ### 3.3: Stage-wise Diagonalization Oracle `diagOracle` -/

/-- State at stage `s`: `(bound, O_s)` where `O_s` is `false` on all strings of length `≥ bound`. -/
def diagStep (st : Nat × Oracle) (s : Nat) : Nat × Oracle :=
  let (B, Os) := st
  let (M, c, d) := enumTriple s
  let n := freshLen B c d
  let x := List.replicate n true
  let t := c * (n ^ d + 1)
  let Q := queriesOf M Os t (initOracleConfig M x)
  let maxLen := Q.foldl (fun acc q => max acc q.length) n
  let nextB := maxLen + 1
  if oracleAcceptsIn M Os t x then
    (nextB, Os)
  else
    let y := pickFreshBitstring n Q
    (nextB, fun q => if q == y then true else Os q)

/-- Stage `s` of the Baker–Gill–Solovay diagonalization. -/
def diagStage : Nat → Nat × Oracle
  | 0 => (0, fun _ => false)
  | s + 1 => diagStep (diagStage s) s

private theorem foldl_max_ge (L : List Bitstring) (init : Nat) :
    init ≤ L.foldl (fun acc q => max acc q.length) init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl init
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init a.length) (ih (max init a.length))

private theorem foldl_max_mem (L : List Bitstring) (init : Nat) :
    ∀ q ∈ L, q.length ≤ L.foldl (fun acc q => max acc q.length) init := by
  induction L generalizing init with
  | nil => intro q hq; simp at hq
  | cons a as ih =>
    intro q hq
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init q.length) (foldl_max_ge as (max init q.length))
    · exact ih (max init a.length) q hmem

private theorem diagStep_fst (B : Nat) (Os : Oracle) (s : Nat) :
    (diagStep (B, Os) s).1 =
    let (M, c, d) := enumTriple s
    let n := freshLen B c d
    let x := List.replicate n true
    let t := c * (n ^ d + 1)
    let Q := queriesOf M Os t (initOracleConfig M x)
    Q.foldl (fun acc q => max acc q.length) n + 1 := by
  unfold diagStep
  dsimp only
  split <;> rfl

private theorem diagStep_snd_true (B : Nat) (Os : Oracle) (s : Nat)
    (hacc : let (M, c, d) := enumTriple s
            let n := freshLen B c d
            oracleAcceptsIn M Os (c * (n ^ d + 1)) (List.replicate n true) = true) :
    (diagStep (B, Os) s).2 = Os := by
  unfold diagStep
  dsimp only at hacc ⊢
  rw [hacc]
  rfl

private theorem diagStep_snd_false (B : Nat) (Os : Oracle) (s : Nat)
    (hacc : let (M, c, d) := enumTriple s
            let n := freshLen B c d
            oracleAcceptsIn M Os (c * (n ^ d + 1)) (List.replicate n true) = false) :
    (diagStep (B, Os) s).2 =
    let (M, c, d) := enumTriple s
    let n := freshLen B c d
    let Q := queriesOf M Os (c * (n ^ d + 1)) (initOracleConfig M (List.replicate n true))
    fun q => if q == pickFreshBitstring n Q then true else Os q := by
  unfold diagStep
  dsimp only at hacc ⊢
  rw [hacc]
  rfl

private theorem diagStage_bound_lt (s : Nat) :
    (diagStage s).1 < (diagStage (s + 1)).1 := by
  change (diagStage s).1 < (diagStep ((diagStage s).1, (diagStage s).2) s).1
  rw [diagStep_fst]
  let B := (diagStage s).1
  let Os := (diagStage s).2
  let M := (enumTriple s).1
  let c := (enumTriple s).2.1
  let d := (enumTriple s).2.2
  let n := freshLen B c d
  have h1 : B ≤ n := (freshLen_spec B c d).1
  have h2 := foldl_max_ge (queriesOf M Os (c * (n ^ d + 1)) (initOracleConfig M (List.replicate n true))) n
  change B < List.foldl (fun acc q => max acc q.length) n
    (queriesOf M Os (c * (n ^ d + 1)) (initOracleConfig M (List.replicate n true))) + 1
  omega

private theorem diagStage_bound_ge (s : Nat) : s ≤ (diagStage s).1 := by
  induction s with
  | zero => exact Nat.le_refl 0
  | succ s ih =>
    have hlt := diagStage_bound_lt s
    omega

private theorem diagStage_zero_above (s : Nat) :
    ∀ q : Bitstring, (diagStage s).1 ≤ q.length → (diagStage s).2 q = false := by
  induction s with
  | zero => intro q _; rfl
  | succ s ih =>
    intro q hq
    change (diagStep ((diagStage s).1, (diagStage s).2) s).1 ≤ q.length at hq
    change (diagStep ((diagStage s).1, (diagStage s).2) s).2 q = false
    rw [diagStep_fst] at hq
    dsimp only at hq
    let B := (diagStage s).1
    let Os := (diagStage s).2
    let M := (enumTriple s).1
    let c := (enumTriple s).2.1
    let d := (enumTriple s).2.2
    let n := freshLen B c d
    let x := List.replicate n true
    let t := c * (n ^ d + 1)
    let Q := queriesOf M Os t (initOracleConfig M x)
    have hBn : B ≤ n := (freshLen_spec B c d).1
    have hltPow : t < 2 ^ n := (freshLen_spec B c d).2
    have hQlt : Q.length < 2 ^ n := Nat.lt_of_le_of_lt (queriesOf_length_le M Os t _) hltPow
    have hnLeMax : n ≤ Q.foldl (fun acc r => max acc r.length) n := foldl_max_ge Q n
    have hqGe : Q.foldl (fun acc r => max acc r.length) n + 1 ≤ q.length := hq
    cases hacc : oracleAcceptsIn M Os t x with
    | true =>
      rw [diagStep_snd_true B Os s hacc]
      exact ih q (by omega)
    | false =>
      rw [diagStep_snd_false B Os s hacc]
      dsimp only
      have hyLen : (pickFreshBitstring n Q).length = n := (pickFreshBitstring_spec n Q hQlt).1
      have hne : (q == pickFreshBitstring n Q) = false := by
        cases h : (q == pickFreshBitstring n Q) with
        | false => rfl
        | true =>
          have heq : q = pickFreshBitstring n Q := beq_iff_eq.mp h
          rw [heq, hyLen] at hqGe
          omega
      change (if q == pickFreshBitstring n Q then true else Os q) = false
      rw [hne]
      exact ih q (by omega)

private theorem diagStage_agree_below (s1 s2 : Nat) (hle : s1 ≤ s2) :
    ∀ q : Bitstring, q.length < (diagStage s1).1 → (diagStage s2).2 q = (diagStage s1).2 q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => intro q _; rfl
  | succ k ih =>
    intro q hq
    have hBmono : (diagStage s1).1 ≤ (diagStage (s1 + k)).1 := by
      clear ih hq
      induction k with
      | zero => exact Nat.le_refl _
      | succ m ihm =>
        have hlt := diagStage_bound_lt (s1 + m)
        rw [← Nat.add_assoc]
        omega
    have hstep : (diagStage (s1 + k + 1)).2 q = (diagStage (s1 + k)).2 q := by
      change (diagStep ((diagStage (s1 + k)).1, (diagStage (s1 + k)).2) (s1 + k)).2 q = (diagStage (s1 + k)).2 q
      let B := (diagStage (s1 + k)).1
      let Os := (diagStage (s1 + k)).2
      let M := (enumTriple (s1 + k)).1
      let c := (enumTriple (s1 + k)).2.1
      let d := (enumTriple (s1 + k)).2.2
      let n := freshLen B c d
      let x := List.replicate n true
      let t := c * (n ^ d + 1)
      let Q := queriesOf M Os t (initOracleConfig M x)
      have hBn : B ≤ n := (freshLen_spec B c d).1
      have hQlt : Q.length < 2 ^ n :=
        Nat.lt_of_le_of_lt (queriesOf_length_le M Os t _) (freshLen_spec B c d).2
      cases hacc : oracleAcceptsIn M Os t x with
      | true =>
        rw [diagStep_snd_true B Os (s1 + k) hacc]
      | false =>
        rw [diagStep_snd_false B Os (s1 + k) hacc]
        dsimp only
        have hyLen : (pickFreshBitstring n Q).length = n := (pickFreshBitstring_spec n Q hQlt).1
        have hne : (q == pickFreshBitstring n Q) = false := by
          cases h : (q == pickFreshBitstring n Q) with
          | false => rfl
          | true =>
            have heq : q = pickFreshBitstring n Q := beq_iff_eq.mp h
            rw [heq, hyLen] at hq
            omega
        change (if q == pickFreshBitstring n Q then true else Os q) = Os q
        rw [hne]
        rfl
    have hadd : s1 + (k + 1) = s1 + k + 1 := by omega
    rw [hadd, hstep]
    exact ih q hq

/-- The limit Baker–Gill–Solovay diagonalization oracle. -/
def diagOracle : Oracle :=
  fun q => (diagStage (q.length + 1)).2 q

private theorem diagOracle_eq_stage (s : Nat) (q : Bitstring) (hq : q.length < (diagStage s).1) :
    diagOracle q = (diagStage s).2 q := by
  unfold diagOracle
  by_cases hle : s ≤ q.length + 1
  · exact diagStage_agree_below s (q.length + 1) hle q hq
  · have hle2 : q.length + 1 ≤ s := by omega
    have hq2 : q.length < (diagStage (q.length + 1)).1 := by
      have := diagStage_bound_ge (q.length + 1)
      omega
    exact (diagStage_agree_below (q.length + 1) s hle2 q hq2).symm

/-- **Baker–Gill–Solovay Separation Theorem:**
There exists an oracle `O` such that `P^O ≠ NP^O`. -/
theorem exists_oracle_P_neq_NP : ∃ O : Oracle, ¬ PEqNPOracle O := by
  refine ⟨diagOracle, ?_⟩
  intro hEq
  have hP : InPOracle diagOracle (bgsLang diagOracle) :=
    hEq (bgsLang diagOracle) (bgsLang_inNPOracle diagOracle)
  obtain ⟨M, c, d, hDec⟩ := hP
  obtain ⟨s, hs⟩ := enumTriple_surj M c d
  let B := (diagStage s).1
  let Os := (diagStage s).2
  let n := freshLen B c d
  let x := List.replicate n true
  let t := c * (n ^ d + 1)
  let Q := queriesOf M Os t (initOracleConfig M x)
  have hBn : B ≤ n := (freshLen_spec B c d).1
  have hltPow : t < 2 ^ n := (freshLen_spec B c d).2
  have hQlt : Q.length < 2 ^ n := Nat.lt_of_le_of_lt (queriesOf_length_le M Os t _) hltPow
  have hnextB : (diagStage (s + 1)).1 = Q.foldl (fun acc q => max acc q.length) n + 1 := by
    change (diagStep (B, Os) s).1 = _
    rw [diagStep_fst, hs]
  have hnLtNextB : n < (diagStage (s + 1)).1 := by
    rw [hnextB]
    have := foldl_max_ge Q n
    omega
  -- Show diagOracle agrees with Os on every query in Q
  have hAgreeQ : ∀ q ∈ Q, Os q = diagOracle q := by
    intro q hq
    have hqLt : q.length < (diagStage (s + 1)).1 := by
      rw [hnextB]
      have := foldl_max_mem Q n q hq
      omega
    rw [diagOracle_eq_stage (s + 1) q hqLt]
    change Os q = (diagStep (B, Os) s).2 q
    cases hacc : oracleAcceptsIn M Os t x with
    | true =>
      have hacc' : (let (M', c', d') := enumTriple s
          let n' := freshLen B c' d'
          oracleAcceptsIn M' Os (c' * (n' ^ d' + 1)) (List.replicate n' true)) = true := by
        rw [hs]; exact hacc
      rw [diagStep_snd_true B Os s hacc']
    | false =>
      have hacc' : (let (M', c', d') := enumTriple s
          let n' := freshLen B c' d'
          oracleAcceptsIn M' Os (c' * (n' ^ d' + 1)) (List.replicate n' true)) = false := by
        rw [hs]; exact hacc
      rw [diagStep_snd_false B Os s hacc']
      rw [hs]
      dsimp only
      have hyNot : pickFreshBitstring n Q ∉ Q := (pickFreshBitstring_spec n Q hQlt).2
      have hne : (q == pickFreshBitstring n Q) = false := by
        cases h : (q == pickFreshBitstring n Q) with
        | false => rfl
        | true =>
          exfalso
          have heq : q = pickFreshBitstring n Q := beq_iff_eq.mp h
          rw [heq] at hq
          exact hyNot hq
      change Os q = if q == pickFreshBitstring n Q then true else Os q
      rw [hne]
      rfl
  -- Therefore M^{diagOracle} produces the exact same run on x as M^{Os}
  have hRunEq : runOracle M diagOracle t (initOracleConfig M x) =
      runOracle M Os t (initOracleConfig M x) :=
    runOracle_agree M Os diagOracle t (initOracleConfig M x) hAgreeQ
  have hAccEq : oracleAcceptsIn M diagOracle t x = oracleAcceptsIn M Os t x := by
    unfold oracleAcceptsIn
    rw [hRunEq]
  have hxLen : x.length = n := List.length_replicate
  have hDecX := (hDec x).2
  rw [hxLen] at hDecX
  -- Case split on whether M^{Os} accepted x
  cases hAcc : oracleAcceptsIn M Os t x with
  | true =>
    have hInL : bgsLang diagOracle x := hDecX.mpr (by rw [hAccEq]; exact hAcc)
    obtain ⟨y, hyLen, hyTrue⟩ := hInL
    rw [hxLen] at hyLen
    have hyLt : y.length < (diagStage (s + 1)).1 := by omega
    rw [diagOracle_eq_stage (s + 1) y hyLt] at hyTrue
    have hacc' : (let (M', c', d') := enumTriple s
        let n' := freshLen B c' d'
        oracleAcceptsIn M' Os (c' * (n' ^ d' + 1)) (List.replicate n' true)) = true := by
      rw [hs]; exact hAcc
    have hOs1 : (diagStage (s + 1)).2 y = Os y := by
      change (diagStep (B, Os) s).2 y = Os y
      rw [diagStep_snd_true B Os s hacc']
    rw [hOs1] at hyTrue
    have hOsFalse : Os y = false := diagStage_zero_above s y (by omega)
    rw [hOsFalse] at hyTrue
    exact absurd hyTrue (by decide)
  | false =>
    let y := pickFreshBitstring n Q
    have hySpec := pickFreshBitstring_spec n Q hQlt
    have hyLen : y.length = n := hySpec.1
    have hyLt : y.length < (diagStage (s + 1)).1 := by omega
    have hacc' : (let (M', c', d') := enumTriple s
        let n' := freshLen B c' d'
        oracleAcceptsIn M' Os (c' * (n' ^ d' + 1)) (List.replicate n' true)) = false := by
      rw [hs]; exact hAcc
    have hyTrue : diagOracle y = true := by
      rw [diagOracle_eq_stage (s + 1) y hyLt]
      change (diagStep (B, Os) s).2 y = true
      rw [diagStep_snd_false B Os s hacc']
      rw [hs]
      dsimp only
      change (if y == y then true else Os y) = true
      simp
    have hInL : bgsLang diagOracle x := ⟨y, by rw [hxLen]; exact hyLen, hyTrue⟩
    have hAccD : oracleAcceptsIn M diagOracle t x = true := hDecX.mp hInL
    rw [hAccEq, hAcc] at hAccD
    exact absurd hAccD (by decide)

/-! ## Section 4: Baker–Gill–Solovay Collapse (`∃ O, PEqNPOracle O`) -/

/-! ### 4.1: Prefix-free Universal Query Encoding & Stratified Universal Oracle -/

/-- Unary encoding of a natural number terminated by `false`: `1^k 0`. -/
def encUnary (k : Nat) : Bitstring := List.replicate k true ++ [false]

/-- Decode `1^k 0 ++ rest` into `some (k, rest)`. -/
def decUnary : Bitstring → Option (Nat × Bitstring)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decUnary rest with
    | none => none
    | some (k, rest') => some (k + 1, rest')

private theorem decUnary_encUnary (k : Nat) (rest : Bitstring) :
    decUnary (encUnary k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (match decUnary (encUnary k ++ rest) with
      | none => none
      | some (k, rest') => some (k + 1, rest')) = some (k + 1, rest)
    rw [ih]

/-- Decode `encodePair x w` into `some (x, w)`. -/
def decPair : Bitstring → Option (Bitstring × Bitstring)
  | false :: true :: rest => some ([], rest)
  | b0 :: b1 :: rest =>
    if b0 == b1 then
      match decPair rest with
      | none => none
      | some (xs, w) => some (b0 :: xs, w)
    else
      none
  | _ => none

private theorem decPair_encodePair (x w : Bitstring) :
    decPair (encodePair x w) = some (x, w) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change (match decPair (encodePair bs w) with
        | none => none
        | some (xs, w') => some (false :: xs, w')) = some (false :: bs, w)
      rw [ih]
    | true =>
      change (match decPair (encodePair bs w) with
        | none => none
        | some (xs, w') => some (true :: xs, w')) = some (true :: bs, w)
      rw [ih]

private theorem decUnary_length_lt {q rest : Bitstring} {k : Nat}
    (h : decUnary q = some (k, rest)) : rest.length < q.length := by
  induction q generalizing k rest with
  | nil => simp [decUnary] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [decUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
    | true =>
      simp only [decUnary] at h
      cases hsub : decUnary bs with
      | none => rw [hsub] at h; simp at h
      | some p =>
        rw [hsub] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have hlt := ih hsub
        simp; omega

private theorem decPair_snd_lt {q x pad : Bitstring}
    (h : decPair q = some (x, pad)) : pad.length < q.length := by
  induction hlen : q.length using Nat.strongRecOn generalizing q x pad with
  | ind m ih =>
    cases q with
    | nil => simp [decPair] at h
    | cons b0 r0 =>
      cases r0 with
      | nil => simp [decPair] at h
      | cons b1 rest =>
        cases b0 with
        | false =>
          cases b1 with
          | true =>
            simp only [decPair, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            simp only [List.length_cons] at hlen
            omega
          | false =>
            simp only [decPair, beq_self_eq_true, ↓reduceIte] at h
            cases hsub : decPair rest with
            | none => rw [hsub] at h; simp at h
            | some p =>
              rw [hsub] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have hlt := ih rest.length (by rw [← hlen]; simp; omega) hsub rfl
              rw [← hlen]; simp; omega
        | true =>
          cases b1 with
          | false => simp [decPair] at h
          | true =>
            simp only [decPair, beq_self_eq_true, ↓reduceIte] at h
            cases hsub : decPair rest with
            | none => rw [hsub] at h; simp at h
            | some p =>
              rw [hsub] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have hlt := ih rest.length (by rw [← hlen]; simp; omega) hsub rfl
              rw [← hlen]; simp; omega

/-- Prefix-free encoding of `(code, cP, dP, x, t)` with `t < q.length`. -/
def encQuery (code cP dP : Nat) (x : Bitstring) (t : Nat) : Bitstring :=
  encUnary code ++ encUnary cP ++ encUnary dP ++ encodePair x (List.replicate t true)

/-- Inverse of `encQuery`. -/
def decQuery (q : Bitstring) : Option (Nat × Nat × Nat × Bitstring × Nat) :=
  match decUnary q with
  | none => none
  | some (code, r1) =>
    match decUnary r1 with
    | none => none
    | some (cP, r2) =>
      match decUnary r2 with
      | none => none
      | some (dP, r3) =>
        match decPair r3 with
        | none => none
        | some (x, pad) => some (code, cP, dP, x, pad.length)

theorem decQuery_encQuery (code cP dP : Nat) (x : Bitstring) (t : Nat) :
    decQuery (encQuery code cP dP x t) = some (code, cP, dP, x, t) := by
  simp only [encQuery, decQuery, List.append_assoc, decUnary_encUnary, decPair_encodePair,
    List.length_replicate]

private theorem decQuery_t_lt {q : Bitstring} {code cP dP : Nat} {x : Bitstring} {t : Nat}
    (h : decQuery q = some (code, cP, dP, x, t)) : t < q.length := by
  unfold decQuery at h
  cases h1 : decUnary q with
  | none => rw [h1] at h; simp at h
  | some p1 =>
    rw [h1] at h
    dsimp only at h
    cases h2 : decUnary p1.2 with
    | none => rw [h2] at h; simp at h
    | some p2 =>
      rw [h2] at h
      dsimp only at h
      cases h3 : decUnary p2.2 with
      | none => rw [h3] at h; simp at h
      | some p3 =>
        rw [h3] at h
        dsimp only at h
        cases h4 : decPair p3.2 with
        | none => rw [h4] at h; simp at h
        | some p4 =>
          rw [h4] at h
          dsimp only at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, _, _, rfl⟩
          have hl1 := decUnary_length_lt h1
          have hl2 := decUnary_length_lt h2
          have hl3 := decUnary_length_lt h3
          have hl4 := decPair_snd_lt h4
          omega

/-- All bitstrings of length `≤ m`. -/
def allBitstringsUpTo : Nat → List Bitstring
  | 0 => allBitstrings 0
  | m + 1 => allBitstringsUpTo m ++ allBitstrings (m + 1)

private theorem mem_allBitstrings (y : Bitstring) : y ∈ allBitstrings y.length := by
  induction y with
  | nil => simp [allBitstrings]
  | cons b bs ih =>
    cases b <;> simp [allBitstrings, ih]

private theorem mem_allBitstringsUpTo (m : Nat) (w : Bitstring) :
    w ∈ allBitstringsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero =>
    simp only [allBitstringsUpTo]
    constructor
    · intro h
      have := allBitstrings_mem_len 0 w h
      omega
    · intro h
      have hw : w.length = 0 := by omega
      rw [← hw]
      exact mem_allBitstrings w
  | succ m ih =>
    simp only [allBitstringsUpTo, List.mem_append, ih]
    constructor
    · rintro (hle | hmem)
      · omega
      · have := allBitstrings_mem_len (m + 1) w hmem
        omega
    · intro hle
      by_cases heq : w.length = m + 1
      · right
        rw [← heq]
        exact mem_allBitstrings w
      · left
        omega

/-- Query-length-stratified universal NP oracle defined by well-founded recursion
on `q.length`. Non-circular because a verifier running for `t` steps can only
issue queries of length `≤ t < q.length`. -/
def univOracle (q : Bitstring) : Bool :=
  match decQuery q with
  | none => false
  | some (code, cP, dP, x, t) =>
    let V := decodeOracleDTM code
    let Olt : Oracle := fun q' =>
      if _h' : q'.length < q.length then univOracle q' else false
    let bound := cP * (x.length ^ dP + 1)
    (allBitstringsUpTo bound).any fun w =>
      oracleAcceptsIn V Olt t (encodePair x w)
termination_by q.length

theorem univOracle_encQuery (V : OracleDTM) (cP dP : Nat) (x : Bitstring) (t : Nat) :
    univOracle (encQuery (encodeOracleDTM V) cP dP x t) = true ↔
    ∃ w : Bitstring, w.length ≤ cP * (x.length ^ dP + 1) ∧
      oracleAcceptsIn V univOracle t (encodePair x w) = true := by
  let q := encQuery (encodeOracleDTM V) cP dP x t
  have hdec : decQuery q = some (encodeOracleDTM V, cP, dP, x, t) :=
    decQuery_encQuery (encodeOracleDTM V) cP dP x t
  have htLt : t < q.length := decQuery_t_lt hdec
  let Olt : Oracle := fun q' =>
    if _h' : q'.length < q.length then univOracle q' else false
  have hUnfold : univOracle q =
      (allBitstringsUpTo (cP * (x.length ^ dP + 1))).any fun w =>
        oracleAcceptsIn V Olt t (encodePair x w) := by
    conv => lhs; unfold univOracle
    simp only [hdec, decodeOracleDTM_encodeOracleDTM, Olt]
  have hAgreeW : ∀ w : Bitstring,
      oracleAcceptsIn V Olt t (encodePair x w) =
      oracleAcceptsIn V univOracle t (encodePair x w) := by
    intro w
    unfold oracleAcceptsIn
    have hRun : runOracle V Olt t (initOracleConfig V (encodePair x w)) =
        runOracle V univOracle t (initOracleConfig V (encodePair x w)) := by
      apply runOracle_agree V univOracle Olt t (initOracleConfig V (encodePair x w))
      intro q' hq'
      have hlen := queriesOf_qlen_le V univOracle t (initOracleConfig V (encodePair x w)) q' hq'
      have hq0 : (initOracleConfig V (encodePair x w)).qBuf.length = 0 := rfl
      have hlt : q'.length < q.length := by omega
      simp only [Olt, hlt, ↓reduceDIte]
    rw [hRun]
  rw [show univOracle (encQuery (encodeOracleDTM V) cP dP x t) = univOracle q from rfl]
  rw [hUnfold, List.any_eq_true]
  constructor
  · rintro ⟨w, hwMem, hwAcc⟩
    rw [mem_allBitstringsUpTo] at hwMem
    rw [hAgreeW w] at hwAcc
    exact ⟨w, hwMem, hwAcc⟩
  · rintro ⟨w, hwLen, hwAcc⟩
    refine ⟨w, (mem_allBitstringsUpTo _ w).mpr hwLen, ?_⟩
    rw [hAgreeW w]
    exact hwAcc

/-! ### 4.2: Polynomial-Time Padding & Query Oracle DTM (`padDecider`) -/

/-- Structured state space for `padDecider`. -/
private inductive PadState (H D K : Nat) where
  | p1Emit (i : Fin H)
  | p2Read
  | p2DupF
  | p2DupT
  | p2Delim
  | p2Rewind
  | p4Start (j : Fin D)
  | p4ToSep (j : Fin D)
  | p4ToEnd (j : Fin D)
  | p4Write0 (j : Fin D)
  | p4RetSep (j : Fin D)
  | p4RetOne (j : Fin D)
  | p4End0 (j : Fin D)
  | p4End1 (j : Fin D)
  | p4BackSep (j : Fin D)
  | p4Restore (j : Fin D)
  | p4Erase
  | p5Emit (i : Fin K)
  | p5Inc0
  | p5Inc0F
  | p5Inc0T
  | p5Set1
  | p5Rewind
  | p5ResetSkip0
  | p5ResetL
  | p5ResetL2
  | p5ResetW0
  | p5ResetL1
  | p5SkipStep
  | p5Skip0
  | p5Skip0F
  | p5Query
  | pAccept
  | pReject
  deriving DecidableEq

private def padNumStates (H D K : Nat) : Nat := H + 10 * D + K + 22

private def padToFin {H D K : Nat} : PadState H D K → Fin (padNumStates H D K)
  | .p1Emit i       => ⟨i.val, by unfold padNumStates; omega⟩
  | .p2Read         => ⟨H, by unfold padNumStates; omega⟩
  | .p2DupF         => ⟨H + 1, by unfold padNumStates; omega⟩
  | .p2DupT         => ⟨H + 2, by unfold padNumStates; omega⟩
  | .p2Delim        => ⟨H + 3, by unfold padNumStates; omega⟩
  | .p2Rewind       => ⟨H + 4, by unfold padNumStates; omega⟩
  | .p4Start j      => ⟨H + 5 + 10 * j.val, by unfold padNumStates; omega⟩
  | .p4ToSep j      => ⟨H + 5 + 10 * j.val + 1, by unfold padNumStates; omega⟩
  | .p4ToEnd j      => ⟨H + 5 + 10 * j.val + 2, by unfold padNumStates; omega⟩
  | .p4Write0 j     => ⟨H + 5 + 10 * j.val + 3, by unfold padNumStates; omega⟩
  | .p4RetSep j     => ⟨H + 5 + 10 * j.val + 4, by unfold padNumStates; omega⟩
  | .p4RetOne j     => ⟨H + 5 + 10 * j.val + 5, by unfold padNumStates; omega⟩
  | .p4End0 j       => ⟨H + 5 + 10 * j.val + 6, by unfold padNumStates; omega⟩
  | .p4End1 j       => ⟨H + 5 + 10 * j.val + 7, by unfold padNumStates; omega⟩
  | .p4BackSep j    => ⟨H + 5 + 10 * j.val + 8, by unfold padNumStates; omega⟩
  | .p4Restore j    => ⟨H + 5 + 10 * j.val + 9, by unfold padNumStates; omega⟩
  | .p4Erase        => ⟨H + 5 + 10 * D, by unfold padNumStates; omega⟩
  | .p5Emit i       => ⟨H + 6 + 10 * D + i.val, by unfold padNumStates; omega⟩
  | .p5Inc0         => ⟨H + 6 + 10 * D + K, by unfold padNumStates; omega⟩
  | .p5Inc0F        => ⟨H + 6 + 10 * D + K + 1, by unfold padNumStates; omega⟩
  | .p5Inc0T        => ⟨H + 6 + 10 * D + K + 2, by unfold padNumStates; omega⟩
  | .p5Set1         => ⟨H + 6 + 10 * D + K + 3, by unfold padNumStates; omega⟩
  | .p5Rewind       => ⟨H + 6 + 10 * D + K + 4, by unfold padNumStates; omega⟩
  | .p5ResetSkip0   => ⟨H + 6 + 10 * D + K + 5, by unfold padNumStates; omega⟩
  | .p5ResetL       => ⟨H + 6 + 10 * D + K + 6, by unfold padNumStates; omega⟩
  | .p5ResetL2      => ⟨H + 6 + 10 * D + K + 7, by unfold padNumStates; omega⟩
  | .p5ResetW0      => ⟨H + 6 + 10 * D + K + 8, by unfold padNumStates; omega⟩
  | .p5ResetL1      => ⟨H + 6 + 10 * D + K + 9, by unfold padNumStates; omega⟩
  | .p5SkipStep     => ⟨H + 6 + 10 * D + K + 10, by unfold padNumStates; omega⟩
  | .p5Skip0        => ⟨H + 6 + 10 * D + K + 11, by unfold padNumStates; omega⟩
  | .p5Skip0F       => ⟨H + 6 + 10 * D + K + 12, by unfold padNumStates; omega⟩
  | .p5Query        => ⟨H + 6 + 10 * D + K + 13, by unfold padNumStates; omega⟩
  | .pAccept        => ⟨H + 6 + 10 * D + K + 14, by unfold padNumStates; omega⟩
  | .pReject        => ⟨H + 6 + 10 * D + K + 15, by unfold padNumStates; omega⟩

private def padOfFin {H D K : Nat} (s : Fin (padNumStates H D K)) : PadState H D K :=
  let v := s.val
  if h1 : v < H then
    .p1Emit ⟨v, h1⟩
  else if h2 : v < H + 5 then
    match v - H with
    | 0 => .p2Read
    | 1 => .p2DupF
    | 2 => .p2DupT
    | 3 => .p2Delim
    | _ => .p2Rewind
  else if h4 : v < H + 5 + 10 * D then
    let u := v - (H + 5)
    let j : Fin D := ⟨u / 10, by omega⟩
    match u % 10 with
    | 0 => .p4Start j
    | 1 => .p4ToSep j
    | 2 => .p4ToEnd j
    | 3 => .p4Write0 j
    | 4 => .p4RetSep j
    | 5 => .p4RetOne j
    | 6 => .p4End0 j
    | 7 => .p4End1 j
    | 8 => .p4BackSep j
    | _ => .p4Restore j
  else if hE : v = H + 5 + 10 * D then
    .p4Erase
  else if h5 : v < H + 6 + 10 * D + K then
    .p5Emit ⟨v - (H + 6 + 10 * D), by omega⟩
  else
    match v - (H + 6 + 10 * D + K) with
    | 0  => .p5Inc0
    | 1  => .p5Inc0F
    | 2  => .p5Inc0T
    | 3  => .p5Set1
    | 4  => .p5Rewind
    | 5  => .p5ResetSkip0
    | 6  => .p5ResetL
    | 7  => .p5ResetL2
    | 8  => .p5ResetW0
    | 9  => .p5ResetL1
    | 10 => .p5SkipStep
    | 11 => .p5Skip0
    | 12 => .p5Skip0F
    | 13 => .p5Query
    | 14 => .pAccept
    | _  => .pReject

private theorem padOfFin_p2 {H D K : Nat} (k : Nat) (hk : k < 5)
    (hlt : H + k < padNumStates H D K) :
    padOfFin ⟨H + k, hlt⟩ =
      match k with
      | 0 => .p2Read
      | 1 => .p2DupF
      | 2 => .p2DupT
      | 3 => .p2Delim
      | _ => .p2Rewind := by
  unfold padOfFin
  have h1 : ¬(H + k < H) := by omega
  have h2 : H + k < H + 5 := by omega
  have hsub : H + k - H = k := by omega
  simp only [h1, ↓reduceDIte, h2, hsub]
  rcases k with _ | _ | _ | _ | k <;> rfl

private theorem padOfFin_p4 {H D K : Nat} (j : Fin D) (k : Nat) (hk : k < 10)
    (hlt : H + 5 + 10 * j.val + k < padNumStates H D K) :
    padOfFin ⟨H + 5 + 10 * j.val + k, hlt⟩ =
      match k with
      | 0 => .p4Start j
      | 1 => .p4ToSep j
      | 2 => .p4ToEnd j
      | 3 => .p4Write0 j
      | 4 => .p4RetSep j
      | 5 => .p4RetOne j
      | 6 => .p4End0 j
      | 7 => .p4End1 j
      | 8 => .p4BackSep j
      | _ => .p4Restore j := by
  unfold padOfFin
  have h1 : ¬(H + 5 + 10 * j.val + k < H) := by omega
  have h2 : ¬(H + 5 + 10 * j.val + k < H + 5) := by omega
  have h4 : H + 5 + 10 * j.val + k < H + 5 + 10 * D := by omega
  have hdiv : (H + 5 + 10 * j.val + k - (H + 5)) / 10 = j.val := by omega
  have hmod : (H + 5 + 10 * j.val + k - (H + 5)) % 10 = k := by omega
  have hj : (⟨(H + 5 + 10 * j.val + k - (H + 5)) / 10, by omega⟩ : Fin D) = j := Fin.ext hdiv
  simp only [h1, h2, ↓reduceDIte, h4, hmod, hj]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

private theorem padOfFin_tail {H D K : Nat} (k : Nat)
    (hlt : H + 6 + 10 * D + K + k < padNumStates H D K) :
    padOfFin ⟨H + 6 + 10 * D + K + k, hlt⟩ =
      match k with
      | 0  => .p5Inc0
      | 1  => .p5Inc0F
      | 2  => .p5Inc0T
      | 3  => .p5Set1
      | 4  => .p5Rewind
      | 5  => .p5ResetSkip0
      | 6  => .p5ResetL
      | 7  => .p5ResetL2
      | 8  => .p5ResetW0
      | 9  => .p5ResetL1
      | 10 => .p5SkipStep
      | 11 => .p5Skip0
      | 12 => .p5Skip0F
      | 13 => .p5Query
      | 14 => .pAccept
      | _  => .pReject := by
  unfold padOfFin
  have h1 : ¬(H + 6 + 10 * D + K + k < H) := by omega
  have h2 : ¬(H + 6 + 10 * D + K + k < H + 5) := by omega
  have h4 : ¬(H + 6 + 10 * D + K + k < H + 5 + 10 * D) := by omega
  have hE : ¬(H + 6 + 10 * D + K + k = H + 5 + 10 * D) := by omega
  have h5 : ¬(H + 6 + 10 * D + K + k < H + 6 + 10 * D + K) := by omega
  have hsub : H + 6 + 10 * D + K + k - (H + 6 + 10 * D + K) = k := by omega
  simp only [h1, h2, h4, hE, h5, ↓reduceDIte, hsub]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

private theorem padOfFin_padToFin {H D K : Nat} (s : PadState H D K) :
    padOfFin (padToFin s) = s := by
  cases s with
  | p1Emit i =>
    unfold padToFin padOfFin
    simp only [i.isLt, ↓reduceDIte]
  | p2Read   => exact padOfFin_p2 0 (by decide) _
  | p2DupF   => exact padOfFin_p2 1 (by decide) _
  | p2DupT   => exact padOfFin_p2 2 (by decide) _
  | p2Delim  => exact padOfFin_p2 3 (by decide) _
  | p2Rewind => exact padOfFin_p2 4 (by decide) _
  | p4Start j   => exact padOfFin_p4 j 0 (by decide) _
  | p4ToSep j   => exact padOfFin_p4 j 1 (by decide) _
  | p4ToEnd j   => exact padOfFin_p4 j 2 (by decide) _
  | p4Write0 j  => exact padOfFin_p4 j 3 (by decide) _
  | p4RetSep j  => exact padOfFin_p4 j 4 (by decide) _
  | p4RetOne j  => exact padOfFin_p4 j 5 (by decide) _
  | p4End0 j    => exact padOfFin_p4 j 6 (by decide) _
  | p4End1 j    => exact padOfFin_p4 j 7 (by decide) _
  | p4BackSep j => exact padOfFin_p4 j 8 (by decide) _
  | p4Restore j => exact padOfFin_p4 j 9 (by decide) _
  | p4Erase =>
    unfold padToFin padOfFin
    have h1 : ¬(H + 5 + 10 * D < H) := by omega
    have h2 : ¬(H + 5 + 10 * D < H + 5) := by omega
    have h4 : ¬(H + 5 + 10 * D < H + 5 + 10 * D) := by omega
    simp only [h1, h2, h4, ↓reduceDIte]
  | p5Emit i =>
    unfold padToFin padOfFin
    have h1 : ¬(H + 6 + 10 * D + i.val < H) := by omega
    have h2 : ¬(H + 6 + 10 * D + i.val < H + 5) := by omega
    have h4 : ¬(H + 6 + 10 * D + i.val < H + 5 + 10 * D) := by omega
    have hE : ¬(H + 6 + 10 * D + i.val = H + 5 + 10 * D) := by omega
    have h5 : H + 6 + 10 * D + i.val < H + 6 + 10 * D + K := by omega
    have hsub : H + 6 + 10 * D + i.val - (H + 6 + 10 * D) = i.val := by omega
    simp only [h1, h2, h4, hE, h5, ↓reduceDIte]
    congr 1; exact Fin.ext hsub
  | p5Inc0       => exact padOfFin_tail 0 _
  | p5Inc0F      => exact padOfFin_tail 1 _
  | p5Inc0T      => exact padOfFin_tail 2 _
  | p5Set1       => exact padOfFin_tail 3 _
  | p5Rewind     => exact padOfFin_tail 4 _
  | p5ResetSkip0 => exact padOfFin_tail 5 _
  | p5ResetL     => exact padOfFin_tail 6 _
  | p5ResetL2    => exact padOfFin_tail 7 _
  | p5ResetW0    => exact padOfFin_tail 8 _
  | p5ResetL1    => exact padOfFin_tail 9 _
  | p5SkipStep   => exact padOfFin_tail 10 _
  | p5Skip0      => exact padOfFin_tail 11 _
  | p5Skip0F     => exact padOfFin_tail 12 _
  | p5Query      => exact padOfFin_tail 13 _
  | pAccept      => exact padOfFin_tail 14 _
  | pReject      => exact padOfFin_tail 15 _

private def padTransAux (hdr : Bitstring) (D K : Nat) (hD : 1 ≤ D) (hK : 1 ≤ K)
    (s : PadState hdr.length D K) (sym : TapeSymbol) :
    OracleAction (padNumStates hdr.length D K) :=
  let toF := @padToFin hdr.length D K
  match s, sym with
  | .p1Emit i, _ =>
    let next :=
      if hi : i.val + 1 < hdr.length then
        PadState.p1Emit ⟨i.val + 1, hi⟩
      else
        PadState.p2Read
    OracleAction.step (toF next) sym Move.stay (some (hdr.get i))
  | .p2Read, TapeSymbol.bit false =>
    OracleAction.step (toF .p2DupF) (TapeSymbol.bit false) Move.stay (some false)
  | .p2Read, TapeSymbol.bit true =>
    OracleAction.step (toF .p2DupT) (TapeSymbol.bit false) Move.stay (some true)
  | .p2Read, TapeSymbol.blank =>
    OracleAction.step (toF .p2Delim) TapeSymbol.blank Move.stay (some false)
  | .p2DupF, _ =>
    OracleAction.step (toF .p2Read) (TapeSymbol.bit false) Move.right (some false)
  | .p2DupT, _ =>
    OracleAction.step (toF .p2Read) (TapeSymbol.bit false) Move.right (some true)
  | .p2Delim, _ =>
    OracleAction.step (toF .p2Rewind) TapeSymbol.blank Move.left (some true)
  | .p2Rewind, TapeSymbol.bit _ =>
    OracleAction.step (toF .p2Rewind) sym Move.left none
  | .p2Rewind, TapeSymbol.blank =>
    OracleAction.step (toF (.p4Start ⟨0, by omega⟩)) TapeSymbol.blank Move.right none
  | .p4Start j, TapeSymbol.bit false =>
    OracleAction.step (toF (.p4ToSep j)) (TapeSymbol.bit true) Move.right none
  | .p4Start j, _ =>
    OracleAction.step (toF (.p4End0 j)) TapeSymbol.blank Move.right none
  | .p4ToSep j, TapeSymbol.bit _ =>
    OracleAction.step (toF (.p4ToSep j)) sym Move.right none
  | .p4ToSep j, TapeSymbol.blank =>
    OracleAction.step (toF (.p4ToEnd j)) TapeSymbol.blank Move.right none
  | .p4ToEnd j, TapeSymbol.bit _ =>
    OracleAction.step (toF (.p4ToEnd j)) sym Move.right none
  | .p4ToEnd j, TapeSymbol.blank =>
    OracleAction.step (toF (.p4Write0 j)) (TapeSymbol.bit false) Move.right none
  | .p4Write0 j, _ =>
    OracleAction.step (toF (.p4RetSep j)) (TapeSymbol.bit false) Move.left none
  | .p4RetSep j, TapeSymbol.bit _ =>
    OracleAction.step (toF (.p4RetSep j)) sym Move.left none
  | .p4RetSep j, TapeSymbol.blank =>
    OracleAction.step (toF (.p4RetOne j)) TapeSymbol.blank Move.left none
  | .p4RetOne j, TapeSymbol.bit false =>
    OracleAction.step (toF (.p4RetOne j)) sym Move.left none
  | .p4RetOne j, _ =>
    OracleAction.step (toF (.p4Start j)) sym Move.right none
  | .p4End0 j, TapeSymbol.bit _ =>
    OracleAction.step (toF (.p4End0 j)) sym Move.right none
  | .p4End0 j, TapeSymbol.blank =>
    OracleAction.step (toF (.p4End1 j)) (TapeSymbol.bit false) Move.right none
  | .p4End1 j, _ =>
    OracleAction.step (toF (.p4BackSep j)) (TapeSymbol.bit true) Move.left none
  | .p4BackSep j, TapeSymbol.bit _ =>
    OracleAction.step (toF (.p4BackSep j)) sym Move.left none
  | .p4BackSep j, TapeSymbol.blank =>
    OracleAction.step (toF (.p4Restore j)) TapeSymbol.blank Move.left none
  | .p4Restore j, TapeSymbol.bit _ =>
    OracleAction.step (toF (.p4Restore j)) (TapeSymbol.bit false) Move.left none
  | .p4Restore j, TapeSymbol.blank =>
    let next :=
      if hj : j.val + 1 < D then
        PadState.p4Start ⟨j.val + 1, hj⟩
      else
        PadState.p4Erase
    OracleAction.step (toF next) TapeSymbol.blank Move.right none
  | .p4Erase, TapeSymbol.bit _ =>
    OracleAction.step (toF .p4Erase) TapeSymbol.blank Move.right none
  | .p4Erase, TapeSymbol.blank =>
    OracleAction.step (toF (.p5Emit ⟨0, by omega⟩)) TapeSymbol.blank Move.right none
  | .p5Emit i, _ =>
    let next :=
      if hi : i.val + 1 < K then
        PadState.p5Emit ⟨i.val + 1, hi⟩
      else
        PadState.p5Inc0
    OracleAction.step (toF next) sym Move.stay (some true)
  | .p5Inc0, TapeSymbol.bit false =>
    OracleAction.step (toF .p5Inc0F) sym Move.right none
  | .p5Inc0, TapeSymbol.bit true =>
    OracleAction.step (toF .p5Inc0T) sym Move.right none
  | .p5Inc0, TapeSymbol.blank =>
    OracleAction.step (toF .p5Query) TapeSymbol.blank Move.stay none
  | .p5Inc0F, TapeSymbol.bit false =>
    OracleAction.step (toF .p5Set1) (TapeSymbol.bit true) Move.left none
  | .p5Inc0F, TapeSymbol.bit true =>
    OracleAction.step (toF .p5ResetSkip0) sym Move.left none
  | .p5Inc0F, TapeSymbol.blank =>
    OracleAction.step (toF .pReject) sym Move.stay none
  | .p5Inc0T, TapeSymbol.bit true =>
    OracleAction.step (toF .p5Inc0) sym Move.right none
  | .p5Inc0T, _ =>
    OracleAction.step (toF .pReject) sym Move.stay none
  | .p5Set1, _ =>
    OracleAction.step (toF .p5Rewind) (TapeSymbol.bit true) Move.left none
  | .p5Rewind, TapeSymbol.bit _ =>
    OracleAction.step (toF .p5Rewind) sym Move.left none
  | .p5Rewind, TapeSymbol.blank =>
    OracleAction.step (toF (.p5Emit ⟨0, by omega⟩)) TapeSymbol.blank Move.right none
  | .p5ResetSkip0, _ =>
    OracleAction.step (toF .p5ResetL) sym Move.left none
  | .p5ResetL, TapeSymbol.blank =>
    OracleAction.step (toF .p5Skip0) TapeSymbol.blank Move.right none
  | .p5ResetL, TapeSymbol.bit true =>
    OracleAction.step (toF .p5ResetL2) sym Move.left none
  | .p5ResetL, TapeSymbol.bit false =>
    OracleAction.step (toF .pReject) sym Move.stay none
  | .p5ResetL2, TapeSymbol.bit true =>
    OracleAction.step (toF .p5ResetW0) (TapeSymbol.bit false) Move.right none
  | .p5ResetL2, TapeSymbol.bit false =>
    OracleAction.step (toF .p5SkipStep) sym Move.right none
  | .p5ResetL2, TapeSymbol.blank =>
    OracleAction.step (toF .pReject) sym Move.stay none
  | .p5ResetW0, _ =>
    OracleAction.step (toF .p5ResetL1) (TapeSymbol.bit false) Move.left none
  | .p5ResetL1, _ =>
    OracleAction.step (toF .p5ResetL) sym Move.left none
  | .p5SkipStep, _ =>
    OracleAction.step (toF .p5Skip0) sym Move.right none
  | .p5Skip0, TapeSymbol.bit false =>
    OracleAction.step (toF .p5Skip0F) sym Move.right none
  | .p5Skip0, _ =>
    OracleAction.step (toF .pReject) sym Move.stay none
  | .p5Skip0F, TapeSymbol.bit false =>
    OracleAction.step (toF .p5Skip0) sym Move.right none
  | .p5Skip0F, TapeSymbol.bit true =>
    OracleAction.step (toF .p5Inc0) sym Move.right none
  | .p5Skip0F, TapeSymbol.blank =>
    OracleAction.step (toF .pReject) sym Move.stay none
  | .p5Query, _ =>
    OracleAction.query (toF .pAccept) (toF .pReject)
  | .pAccept, _ =>
    OracleAction.step (toF .pAccept) sym Move.stay none
  | .pReject, _ =>
    OracleAction.step (toF .pReject) sym Move.stay none

/-- Header `encUnary code ++ encUnary cP ++ encUnary dP` for `padDecider`. -/
private def padHdr (code cP dP : Nat) : Bitstring :=
  encUnary code ++ encUnary cP ++ encUnary dP

private theorem padHdr_pos (code cP dP : Nat) : 0 < (padHdr code cP dP).length := by
  simp [padHdr, encUnary]; omega

/-- Polynomial-time Oracle DTM that constructs `encQuery code cP dP x (K * (|x| + 1)^D)`
in `qBuf`, queries the oracle once, and accepts iff the oracle returns `true`. -/
abbrev padDecider (code cP dP K D : Nat) (hK : 1 ≤ K) (hD : 1 ≤ D) : OracleDTM where
  numStates := padNumStates (padHdr code cP dP).length D K
  start := padToFin (.p1Emit ⟨0, padHdr_pos code cP dP⟩)
  accept := padToFin .pAccept
  reject := padToFin .pReject
  accept_ne_reject := by
    intro h
    have hv := congrArg Fin.val h
    simp [padToFin] at hv
  transition := fun s sym =>
    padTransAux (padHdr code cP dP) D K hD hK (padOfFin s) sym

/-- Every symbol in `r` is `TapeSymbol.blank`. -/
private def allBlank (r : List TapeSymbol) : Prop :=
  ∀ s ∈ r, s = TapeSymbol.blank

private theorem allBlank_nil : allBlank [] := by
  intro s hs; simp at hs

private theorem allBlank_cons {r : List TapeSymbol} (h : allBlank r) :
    allBlank (TapeSymbol.blank :: r) := by
  intro s hs
  simp only [List.mem_cons] at hs
  rcases hs with rfl | hm
  · rfl
  · exact h s hm

private theorem allBlank_tail {r : List TapeSymbol} (h : allBlank r) :
    allBlank r.tail := by
  cases r with
  | nil => exact allBlank_nil
  | cons a as =>
    intro s hs
    exact h s (List.mem_cons_of_mem a hs)

private theorem allBlank_head (l : List TapeSymbol) {r : List TapeSymbol} (h : allBlank r) :
    (tapeAt l r).head = TapeSymbol.blank ∧ (tapeAt l r).right = r.tail := by
  cases r with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as =>
    have ha : a = TapeSymbol.blank := h a List.mem_cons_self
    subst ha
    exact ⟨rfl, rfl⟩

/-- Every symbol in `r` is a non-blank bit. -/
private def allBit (r : List TapeSymbol) : Prop :=
  ∀ s ∈ r, ∃ b : Bool, s = TapeSymbol.bit b

private theorem allBit_nil : allBit [] := by
  intro s hs; simp at hs

private theorem allBit_cons {b : Bool} {r : List TapeSymbol} (h : allBit r) :
    allBit (TapeSymbol.bit b :: r) := by
  intro s hs
  simp only [List.mem_cons] at hs
  rcases hs with rfl | hm
  · exact ⟨b, rfl⟩
  · exact h s hm

private theorem allBit_append {r1 r2 : List TapeSymbol} (h1 : allBit r1) (h2 : allBit r2) :
    allBit (r1 ++ r2) := by
  intro s hs
  simp only [List.mem_append] at hs
  rcases hs with hm | hm
  · exact h1 s hm
  · exact h2 s hm

private theorem allBit_reverse {r : List TapeSymbol} (h : allBit r) : allBit r.reverse := by
  intro s hs
  exact h s (List.mem_reverse.mp hs)

private theorem allBit_replicate (n : Nat) (b : Bool) :
    allBit (List.replicate n (TapeSymbol.bit b)) := by
  intro s hs
  exact ⟨b, List.eq_of_mem_replicate hs⟩

private theorem pad_step {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (s : PadState (padHdr code cP dP).length D K)
    (hneA : s ≠ .pAccept) (hneR : s ≠ .pReject) (w : Tape) (q : Bitstring) :
    stepOracle (padDecider code cP dP K D hK hD) O
      { state := padToFin s, work := w, qBuf := q } =
    match padTransAux (padHdr code cP dP) D K hD hK s w.head with
    | OracleAction.step next write dir qWrite =>
      let nextQ := match qWrite with | none => q | some b => q ++ [b]
      { state := next, work := moveTape w write dir, qBuf := nextQ }
    | OracleAction.query onTrue onFalse =>
      let next := if O q then onTrue else onFalse
      { state := next, work := w, qBuf := [] } := by
  have hne : ¬(padToFin s = padToFin (H := (padHdr code cP dP).length) (D := D) (K := K) .pAccept ∨
               padToFin s = padToFin (H := (padHdr code cP dP).length) (D := D) (K := K) .pReject) := by
    rintro (h | h)
    · have := congrArg padOfFin h
      rw [padOfFin_padToFin, padOfFin_padToFin] at this
      exact hneA this
    · have := congrArg padOfFin h
      rw [padOfFin_padToFin, padOfFin_padToFin] at this
      exact hneR this
  unfold stepOracle
  simp only [hne, ↓reduceIte, padOfFin_padToFin]
  cases padTransAux (padHdr code cP dP) D K hD hK s w.head with
  | step next write dir qWrite => cases qWrite <;> rfl
  | query onTrue onFalse => rfl

private theorem moveTape_stay_self (w : Tape) : moveTape w w.head Move.stay = w := by
  cases w; rfl

private theorem moveTape_right_tapeAt (l : List TapeSymbol) (a wSym : TapeSymbol) (rs : List TapeSymbol) :
    moveTape (tapeAt l (a :: rs)) wSym Move.right = tapeAt (wSym :: l) rs := by
  cases rs <;> rfl

private theorem moveTape_left_tapeAt_cons (lSym : TapeSymbol) (ls : List TapeSymbol)
    (wSym : TapeSymbol) (r : List TapeSymbol) :
    moveTape (tapeAt (lSym :: ls) r) wSym Move.left =
    match r with
    | [] => tapeAt ls [lSym, wSym]
    | _ :: rs => tapeAt ls (lSym :: wSym :: rs) := by
  cases r <;> rfl

private theorem drop_eq_cons_getElem {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.drop i = l[i]'h :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih i (by simpa using h)

-- Phase 1: emit hdr[i..] into qBuf in (H - i) steps without modifying work tape.
private theorem pad_phase1 {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (w : Tape) (k : Nat) (hk : k ≤ (padHdr code cP dP).length) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O k
      { state := if h : (padHdr code cP dP).length - k < (padHdr code cP dP).length then
                   padToFin (.p1Emit ⟨(padHdr code cP dP).length - k, h⟩)
                 else padToFin .p2Read
        work := w
        qBuf := q } =
    { state := padToFin .p2Read
      work := w
      qBuf := q ++ (padHdr code cP dP).drop ((padHdr code cP dP).length - k) } := by
  induction k generalizing q with
  | zero =>
    simp [runOracle, List.drop_length]
  | succ k ih =>
    have hlt : (padHdr code cP dP).length - (k + 1) < (padHdr code cP dP).length := by omega
    have hstep : runOracle (padDecider code cP dP K D hK hD) O (k + 1)
        { state := padToFin (.p1Emit ⟨(padHdr code cP dP).length - (k + 1), hlt⟩)
          work := w
          qBuf := q } =
        runOracle (padDecider code cP dP K D hK hD) O k
          { state := if h : (padHdr code cP dP).length - k < (padHdr code cP dP).length then
                       padToFin (.p1Emit ⟨(padHdr code cP dP).length - k, h⟩)
                     else padToFin .p2Read
            work := w
            qBuf := q ++ [(padHdr code cP dP)[(padHdr code cP dP).length - (k + 1)]'hlt] } := by
      simp only [runOracle]
      rw [pad_step O (.p1Emit ⟨(padHdr code cP dP).length - (k + 1), hlt⟩) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape_stay_self, List.get_eq_getElem]
      have hidx : (padHdr code cP dP).length - (k + 1) + 1 = (padHdr code cP dP).length - k := by omega
      by_cases hnext : (padHdr code cP dP).length - k < (padHdr code cP dP).length
      · have hnext' : (padHdr code cP dP).length - (k + 1) + 1 < (padHdr code cP dP).length := by omega
        simp only [hnext, hnext', ↓reduceDIte]
        have hfin : (⟨(padHdr code cP dP).length - (k + 1) + 1, hnext'⟩ : Fin (padHdr code cP dP).length) =
            ⟨(padHdr code cP dP).length - k, hnext⟩ := Fin.ext hidx
        rw [hfin]
      · have hnext' : ¬((padHdr code cP dP).length - (k + 1) + 1 < (padHdr code cP dP).length) := by omega
        simp only [hnext, hnext', ↓reduceDIte]
    simp only [hlt, ↓reduceDIte]
    rw [hstep, ih (by omega) (q ++ [(padHdr code cP dP)[(padHdr code cP dP).length - (k + 1)]'hlt])]
    congr 1
    have hdrop : (padHdr code cP dP).drop ((padHdr code cP dP).length - (k + 1)) =
        (padHdr code cP dP)[(padHdr code cP dP).length - (k + 1)]'hlt ::
          (padHdr code cP dP).drop ((padHdr code cP dP).length - k) := by
      have h1 := drop_eq_cons_getElem (padHdr code cP dP) ((padHdr code cP dP).length - (k + 1)) hlt
      have hidx : (padHdr code cP dP).length - (k + 1) + 1 = (padHdr code cP dP).length - k := by omega
      rw [hidx] at h1
      exact h1
    rw [hdrop, List.append_assoc]
    simp

-- Phase 2a: scan x, emit (x.flatMap fun b => [b, b]), replace with 0^|x| on work tape.
private theorem pad_phase2_scan {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (x : Bitstring) (l : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (2 * x.length)
      { state := padToFin .p2Read
        work := tapeAt l (x.map TapeSymbol.bit)
        qBuf := q } =
    { state := padToFin .p2Read
      work := { left := List.replicate x.length (TapeSymbol.bit false) ++ l,
                head := TapeSymbol.blank, right := [] }
      qBuf := q ++ x.flatMap (fun b => [b, b]) } := by
  induction x generalizing l q with
  | nil => simp [runOracle, tapeAt]
  | cons b bs ih =>
    have hlen : 2 * (b :: bs).length = 2 + 2 * bs.length := by simp; omega
    rw [hlen, runOracle_add]
    have h2 : runOracle (padDecider code cP dP K D hK hD) O 2
        { state := padToFin .p2Read
          work := tapeAt l ((b :: bs).map TapeSymbol.bit)
          qBuf := q } =
        { state := padToFin .p2Read
          work := tapeAt (TapeSymbol.bit false :: l) (bs.map TapeSymbol.bit)
          qBuf := q ++ [b, b] } := by
      cases b with
      | false =>
        simp only [runOracle, List.map_cons, tapeAt]
        rw [pad_step O .p2Read (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, moveTape]
        rw [pad_step O .p2DupF (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, List.append_assoc, List.cons_append, List.nil_append]
        cases bs <;> rfl
      | true =>
        simp only [runOracle, List.map_cons, tapeAt]
        rw [pad_step O .p2Read (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, moveTape]
        rw [pad_step O .p2DupT (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, List.append_assoc, List.cons_append, List.nil_append]
        cases bs <;> rfl
    rw [h2, ih (TapeSymbol.bit false :: l) (q ++ [b, b])]
    simp only [List.length_cons, List.replicate_succ, List.flatMap_cons, List.append_assoc]
    congr 2
    have : List.replicate bs.length (TapeSymbol.bit false) ++ TapeSymbol.bit false :: l =
        TapeSymbol.bit false :: List.replicate bs.length (TapeSymbol.bit false) ++ l := by
      clear ih h2
      induction bs.length with
      | zero => rfl
      | succ m ihm =>
        simp only [List.replicate_succ, List.cons_append] at ihm ⊢
        rw [ihm]
    simpa [List.cons_append] using this

private abbrev tapeLeftSyms (bs lB r : List TapeSymbol) : Tape :=
  match bs with
  | [] => { left := lB, head := TapeSymbol.blank, right := r }
  | s :: ss => { left := ss ++ (TapeSymbol.blank :: lB), head := s, right := r }

-- Generic left-scan past `allBit` symbols for a rewinding state `st`.
private theorem pad_scanLeft_bits {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (st nextSt : PadState (padHdr code cP dP).length D K)
    (hneA : st ≠ .pAccept) (hneR : st ≠ .pReject)
    (hBit : ∀ b, padTransAux (padHdr code cP dP) D K hD hK st (TapeSymbol.bit b) =
      OracleAction.step (padToFin st) (TapeSymbol.bit b) Move.left none)
    (hBlank : padTransAux (padHdr code cP dP) D K hD hK st TapeSymbol.blank =
      OracleAction.step (padToFin nextSt) TapeSymbol.blank Move.right none)
    (bs : List TapeSymbol) (hbs : allBit bs) (lB r : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (bs.length + 1)
      { state := padToFin st
        work := tapeLeftSyms bs lB r
        qBuf := q } =
    { state := padToFin nextSt
      work := tapeAt (TapeSymbol.blank :: lB) (bs.reverse ++ r)
      qBuf := q } := by
  induction bs generalizing r with
  | nil =>
    simp only [List.length_nil, runOracle, List.reverse_nil, List.nil_append, tapeLeftSyms]
    rw [pad_step O st hneA hneR]
    rw [hBlank]
    cases r <;> rfl
  | cons s ss ih =>
    obtain ⟨b, rfl⟩ := hbs s List.mem_cons_self
    have hss : allBit ss := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hlen : (TapeSymbol.bit b :: ss).length + 1 = 1 + (ss.length + 1) := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin st
          work := tapeLeftSyms (TapeSymbol.bit b :: ss) lB r
          qBuf := q } =
        { state := padToFin st
          work := tapeLeftSyms ss lB (TapeSymbol.bit b :: r)
          qBuf := q } := by
      simp only [runOracle, tapeLeftSyms]
      rw [pad_step O st hneA hneR]
      rw [hBit b]
      cases ss <;> rfl
    rw [h1, ih hss (TapeSymbol.bit b :: r)]
    simp [List.reverse_cons, List.append_assoc]

-- Generic left-scan past `allBit` symbols that stops on `blank` and moves `left` (not right).
private theorem pad_scanLeft_bits_moveLeft {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (st nextSt : PadState (padHdr code cP dP).length D K)
    (hneA : st ≠ .pAccept) (hneR : st ≠ .pReject)
    (hBit : ∀ b, padTransAux (padHdr code cP dP) D K hD hK st (TapeSymbol.bit b) =
      OracleAction.step (padToFin st) (TapeSymbol.bit b) Move.left none)
    (hBlank : padTransAux (padHdr code cP dP) D K hD hK st TapeSymbol.blank =
      OracleAction.step (padToFin nextSt) TapeSymbol.blank Move.left none)
    (bs : List TapeSymbol) (hbs : allBit bs) (lHead : TapeSymbol) (lRest r : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (bs.length + 1)
      { state := padToFin st
        work := tapeLeftSyms bs (lHead :: lRest) r
        qBuf := q } =
    { state := padToFin nextSt
      work := { left := lRest, head := lHead, right := TapeSymbol.blank :: (bs.reverse ++ r) }
      qBuf := q } := by
  induction bs generalizing r with
  | nil =>
    simp only [List.length_nil, runOracle, List.reverse_nil, List.nil_append, tapeLeftSyms]
    rw [pad_step O st hneA hneR]
    rw [hBlank]
    rfl
  | cons s ss ih =>
    obtain ⟨b, rfl⟩ := hbs s List.mem_cons_self
    have hss : allBit ss := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hlen : (TapeSymbol.bit b :: ss).length + 1 = 1 + (ss.length + 1) := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin st
          work := tapeLeftSyms (TapeSymbol.bit b :: ss) (lHead :: lRest) r
          qBuf := q } =
        { state := padToFin st
          work := tapeLeftSyms ss (lHead :: lRest) (TapeSymbol.bit b :: r)
          qBuf := q } := by
      simp only [runOracle, tapeLeftSyms]
      rw [pad_step O st hneA hneR]
      rw [hBit b]
      cases ss <;> rfl
    rw [h1, ih hss (TapeSymbol.bit b :: r)]
    simp [List.reverse_cons, List.append_assoc]

-- Generic right-scan past `allBit` symbols, stopping at the first blank.
private theorem pad_scanRight_bits {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (st : PadState (padHdr code cP dP).length D K)
    (hneA : st ≠ .pAccept) (hneR : st ≠ .pReject)
    (hBit : ∀ b, padTransAux (padHdr code cP dP) D K hD hK st (TapeSymbol.bit b) =
      OracleAction.step (padToFin st) (TapeSymbol.bit b) Move.right none)
    (bs : List TapeSymbol) (hbs : allBit bs) (l rB : List TapeSymbol) (hrB : allBlank rB) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O bs.length
      { state := padToFin st
        work := tapeAt l (bs ++ rB)
        qBuf := q } =
    { state := padToFin st
      work := { left := bs.reverse ++ l, head := TapeSymbol.blank, right := rB.tail }
      qBuf := q } := by
  induction bs generalizing l with
  | nil =>
    simp only [List.length_nil, runOracle, List.nil_append, List.reverse_nil]
    cases rB with
    | nil => rfl
    | cons a as =>
      have ha : a = TapeSymbol.blank := hrB a List.mem_cons_self
      subst ha; rfl
  | cons s ss ih =>
    obtain ⟨b, rfl⟩ := hbs s List.mem_cons_self
    have hss : allBit ss := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hlen : (TapeSymbol.bit b :: ss).length = 1 + ss.length := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin st
          work := tapeAt l ((TapeSymbol.bit b :: ss) ++ rB)
          qBuf := q } =
        { state := padToFin st
          work := tapeAt (TapeSymbol.bit b :: l) (ss ++ rB)
          qBuf := q } := by
      simp only [runOracle, List.cons_append, tapeAt]
      rw [pad_step O st hneA hneR]
      rw [hBit b]
      cases ss with
      | nil => cases rB <;> rfl
      | cons _ _ => rfl
    rw [h1, ih hss (TapeSymbol.bit b :: l)]
    simp [List.reverse_cons, List.append_assoc]

-- Generic right-scan past `allBit` symbols followed by an explicit `blank :: rest`.
private theorem pad_scanRight_bits_sep {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (st nextSt : PadState (padHdr code cP dP).length D K)
    (hneA : st ≠ .pAccept) (hneR : st ≠ .pReject)
    (hBit : ∀ b, padTransAux (padHdr code cP dP) D K hD hK st (TapeSymbol.bit b) =
      OracleAction.step (padToFin st) (TapeSymbol.bit b) Move.right none)
    (hBlank : padTransAux (padHdr code cP dP) D K hD hK st TapeSymbol.blank =
      OracleAction.step (padToFin nextSt) TapeSymbol.blank Move.right none)
    (bs : List TapeSymbol) (hbs : allBit bs) (l rest : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (bs.length + 1)
      { state := padToFin st
        work := tapeAt l (bs ++ TapeSymbol.blank :: rest)
        qBuf := q } =
    { state := padToFin nextSt
      work := tapeAt (TapeSymbol.blank :: bs.reverse ++ l) rest
      qBuf := q } := by
  induction bs generalizing l with
  | nil =>
    simp only [List.length_nil, runOracle, List.nil_append, List.reverse_nil, tapeAt]
    rw [pad_step O st hneA hneR]
    rw [hBlank]
    cases rest <;> rfl
  | cons s ss ih =>
    obtain ⟨b, rfl⟩ := hbs s List.mem_cons_self
    have hss : allBit ss := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hlen : (TapeSymbol.bit b :: ss).length + 1 = 1 + (ss.length + 1) := by simp; omega
    rw [hlen, runOracle_add]
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin st
          work := tapeAt l ((TapeSymbol.bit b :: ss) ++ TapeSymbol.blank :: rest)
          qBuf := q } =
        { state := padToFin st
          work := tapeAt (TapeSymbol.bit b :: l) (ss ++ TapeSymbol.blank :: rest)
          qBuf := q } := by
      simp only [runOracle, List.cons_append, tapeAt]
      rw [pad_step O st hneA hneR]
      rw [hBit b]
      rfl
    rw [h1, ih hss (TapeSymbol.bit b :: l)]
    simp [List.reverse_cons, List.append_assoc]

-- Phase 2 combined: from `p2Read` on `x` to `p4Start 0` with `0^n | blank`.
private theorem pad_phase2 {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (x : Bitstring) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (3 * x.length + 3)
      { state := padToFin .p2Read
        work := tapeAt [] (x.map TapeSymbol.bit)
        qBuf := q } =
    { state := padToFin (.p4Start ⟨0, by omega⟩)
      work := tapeAt [TapeSymbol.blank]
        (List.replicate x.length (TapeSymbol.bit false) ++ [TapeSymbol.blank])
      qBuf := q ++ encodePair x [] } := by
  have hsplit : 3 * x.length + 3 = (2 * x.length + 2) + (x.length + 1) := by omega
  rw [hsplit, runOracle_add _ _ _ (x.length + 1), runOracle_add _ _ _ 2]
  rw [pad_phase2_scan O x [] q]
  simp only [List.append_nil]
  have hdelim : runOracle (padDecider code cP dP K D hK hD) O 2
      { state := padToFin .p2Read
        work := { left := List.replicate x.length (TapeSymbol.bit false),
                  head := TapeSymbol.blank, right := [] }
        qBuf := q ++ x.flatMap (fun b => [b, b]) } =
      { state := padToFin .p2Rewind
        work := match List.replicate x.length (TapeSymbol.bit false) with
          | [] => { left := [], head := TapeSymbol.blank, right := [TapeSymbol.blank] }
          | s :: ss => { left := ss, head := s, right := [TapeSymbol.blank] }
        qBuf := q ++ encodePair x [] } := by
    simp only [runOracle]
    rw [pad_step O .p2Read (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux, moveTape]
    rw [pad_step O .p2Delim (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux, encodePair, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    cases List.replicate x.length (TapeSymbol.bit false) <;> rfl
  rw [hdelim]
  -- Direct rewind past `0^|x|` to left blank for `lB = []` (empty left edge):
  have hrew0 : ∀ (m : Nat) (r : List TapeSymbol) (q' : Bitstring),
      runOracle (padDecider code cP dP K D hK hD) O (m + 1)
        { state := padToFin .p2Rewind
          work := match List.replicate m (TapeSymbol.bit false) with
            | [] => { left := [], head := TapeSymbol.blank, right := r }
            | s :: ss => { left := ss, head := s, right := r }
          qBuf := q' } =
      { state := padToFin (.p4Start ⟨0, by omega⟩)
        work := tapeAt [TapeSymbol.blank] (List.replicate m (TapeSymbol.bit false) ++ r)
        qBuf := q' } := by
    intro m
    induction m with
    | zero =>
      intro r q'
      simp only [List.replicate_zero, runOracle, List.nil_append]
      rw [pad_step O .p2Rewind (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases r <;> rfl
    | succ m ihm =>
      intro r q'
      have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
      rw [hlen, runOracle_add]
      have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
          { state := padToFin .p2Rewind
            work := { left := List.replicate m (TapeSymbol.bit false),
                      head := TapeSymbol.bit false, right := r }
            qBuf := q' } =
          { state := padToFin .p2Rewind
            work := match List.replicate m (TapeSymbol.bit false) with
              | [] => { left := [], head := TapeSymbol.blank, right := TapeSymbol.bit false :: r }
              | s :: ss => { left := ss, head := s, right := TapeSymbol.bit false :: r }
            qBuf := q' } := by
        simp only [runOracle]
        rw [pad_step O .p2Rewind (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux]
        cases m <;> rfl
      simp only [List.replicate_succ] at h1 ⊢
      rw [h1, ihm (TapeSymbol.bit false :: r) q']
      congr 2
      clear ihm h1 hlen
      induction m with
      | zero => rfl
      | succ k ihk =>
        simp only [List.replicate_succ, List.cons_append] at ihk ⊢
        rw [ihk]
  exact hrew0 x.length [TapeSymbol.blank] (q ++ encodePair x [])

private abbrev tapeLeftRepFalse (m : Nat) (lRest r : List TapeSymbol) : Tape :=
  match m with
  | 0 => { left := lRest, head := TapeSymbol.bit true, right := r }
  | m' + 1 => { left := List.replicate m' (TapeSymbol.bit false) ++ (TapeSymbol.bit true :: lRest),
                head := TapeSymbol.bit false, right := r }

private abbrev tapeLeftRepTrue (m : Nat) (lB r : List TapeSymbol) : Tape :=
  match m with
  | 0 => { left := lB, head := TapeSymbol.blank, right := r }
  | m' + 1 => { left := List.replicate m' (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB),
                head := TapeSymbol.bit true, right := r }

-- Helper for `p4RetOne`: scan left past `m` copies of `0` until hitting `1`, then step right.
private theorem pad_p4_retOne {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (j : Fin D) (m : Nat) (lRest r : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (m + 1)
      { state := padToFin (.p4RetOne j)
        work := tapeLeftRepFalse m lRest r
        qBuf := q } =
    { state := padToFin (.p4Start j)
      work := tapeAt (TapeSymbol.bit true :: lRest)
        (List.replicate m (TapeSymbol.bit false) ++ r)
      qBuf := q } := by
  induction m generalizing r with
  | zero =>
    simp only [runOracle, List.replicate_zero, List.nil_append, tapeLeftRepFalse]
    rw [pad_step O (.p4RetOne j) (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux]
    cases r <;> rfl
  | succ m ih =>
    have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
    rw [hlen, runOracle_add]
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin (.p4RetOne j)
          work := tapeLeftRepFalse (m + 1) lRest r
          qBuf := q } =
        { state := padToFin (.p4RetOne j)
          work := tapeLeftRepFalse m lRest (TapeSymbol.bit false :: r)
          qBuf := q } := by
      simp only [runOracle, tapeLeftRepFalse]
      rw [pad_step O (.p4RetOne j) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases m <;> rfl
    rw [h1, ih (TapeSymbol.bit false :: r)]
    congr 2
    clear ih h1 hlen
    induction m with
    | zero => rfl
    | succ k ihk =>
      simp only [List.replicate_succ, List.cons_append] at ihk ⊢
      rw [ihk]

-- Helper for `p4Restore`: scan left replacing `m` copies of `1` with `0` until `blank`, then step right.
private theorem pad_p4_restore {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (j : Fin D) (m : Nat) (lB r : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (m + 1)
      { state := padToFin (.p4Restore j)
        work := tapeLeftRepTrue m lB r
        qBuf := q } =
    { state := padToFin (if hj : j.val + 1 < D then .p4Start ⟨j.val + 1, hj⟩ else .p4Erase)
      work := tapeAt (TapeSymbol.blank :: lB)
        (List.replicate m (TapeSymbol.bit false) ++ r)
      qBuf := q } := by
  induction m generalizing r with
  | zero =>
    simp only [runOracle, List.replicate_zero, List.nil_append, tapeLeftRepTrue]
    rw [pad_step O (.p4Restore j) (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux]
    cases r <;> rfl
  | succ m ih =>
    have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
    rw [hlen, runOracle_add]
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin (.p4Restore j)
          work := tapeLeftRepTrue (m + 1) lB r
          qBuf := q } =
        { state := padToFin (.p4Restore j)
          work := tapeLeftRepTrue m lB (TapeSymbol.bit false :: r)
          qBuf := q } := by
      simp only [runOracle, tapeLeftRepTrue]
      rw [pad_step O (.p4Restore j) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases m <;> rfl
    rw [h1, ih (TapeSymbol.bit false :: r)]
    congr 2
    clear ih h1 hlen
    induction m with
    | zero => rfl
    | succ k ihk =>
      simp only [List.replicate_succ, List.cons_append] at ihk ⊢
      rw [ihk]

private abbrev repFalseHead (rem : Nat) : TapeSymbol :=
  match rem with | 0 => TapeSymbol.bit true | _ + 1 => TapeSymbol.bit false

private abbrev repFalseTail (rem : Nat) (lRest : List TapeSymbol) : List TapeSymbol :=
  match rem with | 0 => lRest | m' + 1 => List.replicate m' (TapeSymbol.bit false) ++ (TapeSymbol.bit true :: lRest)

private abbrev repTrueHead (n : Nat) : TapeSymbol :=
  match n with | 0 => TapeSymbol.blank | _ + 1 => TapeSymbol.bit true

private abbrev repTrueTail (n : Nat) (lB : List TapeSymbol) : List TapeSymbol :=
  match n with | 0 => lB | m' + 1 => List.replicate m' (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB)

-- One iteration of the inner copy loop in Phase 4: turns one `0` into `1` and appends `00`.
private theorem pad_p4_copyOne {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (j : Fin D) (rem : Nat) (lRest : List TapeSymbol)
    (out rB : List TapeSymbol) (hout : allBit out) (hrB : allBlank rB) (q : Bitstring) :
    ∃ rB', allBlank rB' ∧
      runOracle (padDecider code cP dP K D hK hD) O (2 * rem + 2 * out.length + 7)
        { state := padToFin (.p4Start j)
          work := tapeAt lRest
            (List.replicate (rem + 1) (TapeSymbol.bit false) ++ TapeSymbol.blank :: (out ++ rB))
          qBuf := q } =
      { state := padToFin (.p4Start j)
        work := tapeAt (TapeSymbol.bit true :: lRest)
          (List.replicate rem (TapeSymbol.bit false) ++ TapeSymbol.blank ::
            ((out ++ [TapeSymbol.bit false, TapeSymbol.bit false]) ++ rB'))
        qBuf := q } := by
  refine ⟨rB.tail.tail, allBlank_tail (allBlank_tail hrB), ?_⟩
  have hsplit : 2 * rem + 2 * out.length + 7 =
      1 + (rem + 1) + out.length + 2 + (out.length + 2) + (rem + 1) := by omega
  rw [hsplit,
      runOracle_add _ _ (1 + (rem + 1) + out.length + 2 + (out.length + 2)) (rem + 1),
      runOracle_add _ _ (1 + (rem + 1) + out.length + 2) (out.length + 2),
      runOracle_add _ _ (1 + (rem + 1) + out.length) 2,
      runOracle_add _ _ (1 + (rem + 1)) out.length,
      runOracle_add _ _ 1 (rem + 1)]
  -- 1. p4Start on `0` -> write `1`, move right -> p4ToSep
  have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
      { state := padToFin (.p4Start j)
        work := tapeAt lRest
          (List.replicate (rem + 1) (TapeSymbol.bit false) ++ TapeSymbol.blank :: (out ++ rB))
        qBuf := q } =
      { state := padToFin (.p4ToSep j)
        work := tapeAt (TapeSymbol.bit true :: lRest)
          (List.replicate rem (TapeSymbol.bit false) ++ TapeSymbol.blank :: (out ++ rB))
        qBuf := q } := by
    simp only [runOracle, List.replicate_succ, List.cons_append]
    rw [pad_step O (.p4Start j) (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux]
    cases rem <;> rfl
  rw [h1]
  -- 2. p4ToSep crosses `rem` zeros + separator blank -> p4ToEnd
  have h2 := pad_scanRight_bits_sep (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD)
    O (.p4ToSep j) (.p4ToEnd j) (fun h => by cases h) (fun h => by cases h)
    (fun b => by rfl) (by rfl)
    (List.replicate rem (TapeSymbol.bit false)) (allBit_replicate rem false)
    (TapeSymbol.bit true :: lRest) (out ++ rB) q
  simp only [List.length_replicate] at h2
  rw [h2]
  -- 3. p4ToEnd crosses `out` -> lands on blank
  rw [pad_scanRight_bits O (.p4ToEnd j) (fun h => by cases h) (fun h => by cases h) (fun b => by rfl)
    out hout _ rB hrB q]
  -- 4. p4ToEnd writes `0` right, p4Write0 writes `0` left -> p4RetSep
  have h4 : runOracle (padDecider code cP dP K D hK hD) O 2
      { state := padToFin (.p4ToEnd j)
        work := { left := out.reverse ++ (TapeSymbol.blank ::
                    (List.replicate rem (TapeSymbol.bit false)).reverse ++
                    (TapeSymbol.bit true :: lRest)),
                  head := TapeSymbol.blank, right := rB.tail }
        qBuf := q } =
      { state := padToFin (.p4RetSep j)
        work := { left := out.reverse ++ (TapeSymbol.blank ::
                    (List.replicate rem (TapeSymbol.bit false)).reverse ++
                    (TapeSymbol.bit true :: lRest)),
                  head := TapeSymbol.bit false,
                  right := TapeSymbol.bit false :: rB.tail.tail }
        qBuf := q } := by
    simp only [runOracle]
    rw [pad_step O (.p4ToEnd j) (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux]
    have htailB : allBlank rB.tail := allBlank_tail hrB
    cases hr : rB.tail with
    | nil =>
      simp only [moveTape, List.tail_nil]
      rw [pad_step O (.p4Write0 j) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape]
    | cons a as =>
      have ha : a = TapeSymbol.blank := htailB a (hr ▸ List.mem_cons_self)
      subst ha
      simp only [moveTape, List.tail_cons]
      rw [pad_step O (.p4Write0 j) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape]
  rw [h4]
  -- 5. p4RetSep scans left past `bit false :: out.reverse` and separator blank -> p4RetOne
  have hrev0 : (List.replicate rem (TapeSymbol.bit false)).reverse =
      List.replicate rem (TapeSymbol.bit false) := List.reverse_replicate
  have h5 := pad_scanLeft_bits_moveLeft (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD)
    O (.p4RetSep j) (.p4RetOne j)
    (fun h => by cases h) (fun h => by cases h) (fun b => by rfl) (by rfl)
    (TapeSymbol.bit false :: out.reverse)
    (allBit_cons (allBit_reverse hout))
    (repFalseHead rem)
    (repFalseTail rem lRest)
    (TapeSymbol.bit false :: rB.tail.tail) q
  have h5len : (TapeSymbol.bit false :: out.reverse).length + 1 = out.length + 1 + 1 := by simp
  rw [h5len] at h5
  have h5eq : (List.replicate rem (TapeSymbol.bit false)).reverse ++ (TapeSymbol.bit true :: lRest) =
      repFalseHead rem :: repFalseTail rem lRest := by
    rw [hrev0]
    cases rem <;> simp [repFalseHead, repFalseTail, List.replicate_succ]
  simp only [List.cons_append]
  rw [h5eq]
  -- Now apply h5
  have h5' : runOracle (padDecider code cP dP K D hK hD) O (out.length + 1 + 1)
      { state := padToFin (.p4RetSep j)
        work := { left := out.reverse ++ (TapeSymbol.blank ::
                    repFalseHead rem :: repFalseTail rem lRest),
                  head := TapeSymbol.bit false,
                  right := TapeSymbol.bit false :: rB.tail.tail }
        qBuf := q } =
      { state := padToFin (.p4RetOne j)
        work := { left := repFalseTail rem lRest,
                  head := repFalseHead rem,
                  right := TapeSymbol.blank :: ((out ++ [TapeSymbol.bit false, TapeSymbol.bit false]) ++ rB.tail.tail) }
        qBuf := q } := by
    simpa [tapeLeftSyms, List.reverse_cons, List.append_assoc] using h5
  rw [h5']
  -- 6. p4RetOne scans left past `rem` zeros to `1` and steps right -> p4Start j
  have h6 := pad_p4_retOne (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD) O j rem lRest
    (TapeSymbol.blank :: ((out ++ [TapeSymbol.bit false, TapeSymbol.bit false]) ++ rB.tail.tail)) q
  cases rem with
  | zero => exact h6
  | succ m' => exact h6

-- Inner copy loop for `k` zeros: turns `0^k` into `1^k` and appends `(00)^k`.
private theorem pad_p4_copyLoop {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (j : Fin D) (k : Nat) (lRest out rB : List TapeSymbol)
    (hout : allBit out) (hrB : allBlank rB) (q : Bitstring) :
    ∃ t rB', t ≤ k * (2 * k + 2 * out.length + 4 * k + 7) ∧ allBlank rB' ∧
      runOracle (padDecider code cP dP K D hK hD) O t
        { state := padToFin (.p4Start j)
          work := tapeAt lRest
            (List.replicate k (TapeSymbol.bit false) ++ TapeSymbol.blank :: (out ++ rB))
          qBuf := q } =
      { state := padToFin (.p4Start j)
        work := tapeAt (List.replicate k (TapeSymbol.bit true) ++ lRest)
          (TapeSymbol.blank :: ((out ++ List.replicate (2 * k) (TapeSymbol.bit false)) ++ rB'))
        qBuf := q } := by
  induction k generalizing lRest out rB with
  | zero =>
    refine ⟨0, rB, by omega, hrB, ?_⟩
    simp [runOracle]
  | succ k ih =>
    obtain ⟨rB1, hrB1, hstep1⟩ := pad_p4_copyOne (hK := hK) (hD := hD) O j k lRest out rB hout hrB q
    have hout1 : allBit (out ++ [TapeSymbol.bit false, TapeSymbol.bit false]) :=
      allBit_append hout (allBit_cons (allBit_cons allBit_nil))
    obtain ⟨t2, rB2, ht2, hrB2, hstep2⟩ :=
      ih (TapeSymbol.bit true :: lRest) (out ++ [TapeSymbol.bit false, TapeSymbol.bit false]) rB1 hout1 hrB1
    refine ⟨(2 * k + 2 * out.length + 7) + t2, rB2, ?_, hrB2, ?_⟩
    · have houtLen : (out ++ [TapeSymbol.bit false, TapeSymbol.bit false]).length = out.length + 2 := by simp
      rw [houtLen] at ht2
      have h1 : (k + 1) * (2 * (k + 1) + 2 * out.length + 4 * (k + 1) + 7) =
          k * (2 * k + 2 * (out.length + 2) + 4 * k + 7) +
            (2 * k + 2 * out.length + 7) + (6 * k + 6) := by
        have ha : 2 * (k + 1) + 2 * out.length + 4 * (k + 1) + 7 = 6 * k + 2 * out.length + 13 := by omega
        have hb : 2 * k + 2 * (out.length + 2) + 4 * k + 7 = 6 * k + 2 * out.length + 11 := by omega
        rw [ha, hb, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_comm k 13, Nat.mul_comm k 11]
        omega
      omega
    · rw [runOracle_add, hstep1, hstep2]
      congr 2
      · have hrep : List.replicate k (TapeSymbol.bit true) ++ TapeSymbol.bit true :: lRest =
            List.replicate (k + 1) (TapeSymbol.bit true) ++ lRest := by
          clear ih hstep1 hstep2 ht2
          induction k with
          | zero => rfl
          | succ m ihm =>
            simp only [List.replicate_succ, List.cons_append] at ihm ⊢
            rw [ihm]
        exact hrep
      · have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2k]
        simp only [List.append_assoc, List.replicate_succ, List.cons_append, List.nil_append]

/-- One counter block representing value `v ≤ n`: `1^(2*v) 0^(2*(n - v)) 0 1`. -/
private def blockSyms (n v : Nat) : List TapeSymbol :=
  List.replicate (2 * v) (TapeSymbol.bit true) ++
  List.replicate (2 * (n - v)) (TapeSymbol.bit false) ++
  [TapeSymbol.bit false, TapeSymbol.bit true]

private theorem allBit_blockSyms (n v : Nat) : allBit (blockSyms n v) :=
  allBit_append
    (allBit_append (allBit_replicate (2 * v) true) (allBit_replicate (2 * (n - v)) false))
    (allBit_cons (allBit_cons allBit_nil))

private theorem blockSyms_length (n v : Nat) (hv : v ≤ n) :
    (blockSyms n v).length = 2 * n + 2 := by
  simp [blockSyms]; omega

-- One full round `j` of Phase 4: appends `blockSyms n 0` to `out` and restores `0^n`.
private theorem pad_p4_round {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (j : Fin D) (n : Nat) (lB out rB : List TapeSymbol)
    (hout : allBit out) (hrB : allBlank rB) (q : Bitstring) :
    ∃ t rB', t ≤ n * (6 * n + 2 * out.length + 7) + 2 * out.length + 5 * n + 6 ∧
      allBlank rB' ∧
      runOracle (padDecider code cP dP K D hK hD) O t
        { state := padToFin (.p4Start j)
          work := tapeAt (TapeSymbol.blank :: lB)
            (List.replicate n (TapeSymbol.bit false) ++ TapeSymbol.blank :: (out ++ rB))
          qBuf := q } =
      { state := padToFin (if hj : j.val + 1 < D then .p4Start ⟨j.val + 1, hj⟩ else .p4Erase)
        work := tapeAt (TapeSymbol.blank :: lB)
          (List.replicate n (TapeSymbol.bit false) ++ TapeSymbol.blank ::
            ((out ++ blockSyms n 0) ++ rB'))
        qBuf := q } := by
  obtain ⟨t1, rB1, ht1, hrB1, hloop⟩ :=
    pad_p4_copyLoop (hK := hK) (hD := hD) O j n (TapeSymbol.blank :: lB) out rB hout hrB q
  let out1 := out ++ List.replicate (2 * n) (TapeSymbol.bit false)
  have hout1 : allBit out1 := allBit_append hout (allBit_replicate (2 * n) false)
  have hout1Len : out1.length = out.length + 2 * n := by simp [out1]
  refine ⟨t1 + 1 + out1.length + 2 + (out1.length + 1 + 1) + (n + 1),
          rB1.tail.tail, ?_, allBlank_tail (allBlank_tail hrB1), ?_⟩
  · have hEq : 2 * n + 2 * out.length + 4 * n + 7 = 6 * n + 2 * out.length + 7 := by omega
    rw [hEq] at ht1
    omega
  · rw [runOracle_add _ _ (t1 + 1 + out1.length + 2 + (out1.length + 1 + 1)) (n + 1),
        runOracle_add _ _ (t1 + 1 + out1.length + 2) (out1.length + 1 + 1),
        runOracle_add _ _ (t1 + 1 + out1.length) 2,
        runOracle_add _ _ (t1 + 1) out1.length,
        runOracle_add _ _ t1 1,
        hloop]
    -- 1. p4Start on separator blank -> move right -> p4End0
    have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
        { state := padToFin (.p4Start j)
          work := tapeAt (List.replicate n (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB))
            (TapeSymbol.blank :: (out1 ++ rB1))
          qBuf := q } =
        { state := padToFin (.p4End0 j)
          work := tapeAt (TapeSymbol.blank :: List.replicate n (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB))
            (out1 ++ rB1)
          qBuf := q } := by
      simp only [runOracle]
      rw [pad_step O (.p4Start j) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases (out1 ++ rB1) <;> rfl
    rw [h1]
    -- 2. p4End0 scans right past `out1`
    rw [pad_scanRight_bits O (.p4End0 j) (fun h => by cases h) (fun h => by cases h) (fun b => by rfl)
      out1 hout1 _ rB1 hrB1 q]
    -- 3. p4End0 writes `0` right, p4End1 writes `1` left -> p4BackSep
    have h3 : runOracle (padDecider code cP dP K D hK hD) O 2
        { state := padToFin (.p4End0 j)
          work := { left := out1.reverse ++
                      (TapeSymbol.blank :: List.replicate n (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB)),
                    head := TapeSymbol.blank, right := rB1.tail }
          qBuf := q } =
        { state := padToFin (.p4BackSep j)
          work := { left := out1.reverse ++
                      (TapeSymbol.blank :: List.replicate n (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB)),
                    head := TapeSymbol.bit false,
                    right := TapeSymbol.bit true :: rB1.tail.tail }
          qBuf := q } := by
      simp only [runOracle]
      rw [pad_step O (.p4End0 j) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      have htailB : allBlank rB1.tail := allBlank_tail hrB1
      cases hr : rB1.tail with
      | nil =>
        simp only [moveTape, List.tail_nil]
        rw [pad_step O (.p4End1 j) (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, moveTape]
      | cons a as =>
        have ha : a = TapeSymbol.blank := htailB a (hr ▸ List.mem_cons_self)
        subst ha
        simp only [moveTape, List.tail_cons]
        rw [pad_step O (.p4End1 j) (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, moveTape]
    rw [h3]
    -- 4. p4BackSep scans left past `bit false :: out1.reverse` and separator blank -> p4Restore
    have h4 := pad_scanLeft_bits_moveLeft (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD) O (.p4BackSep j) (.p4Restore j)
      (fun h => by cases h) (fun h => by cases h) (fun b => by rfl) (by rfl)
      (TapeSymbol.bit false :: out1.reverse)
      (allBit_cons (allBit_reverse hout1))
      (repTrueHead n)
      (repTrueTail n lB)
      (TapeSymbol.bit true :: rB1.tail.tail) q
    have h4len : (TapeSymbol.bit false :: out1.reverse).length + 1 = out1.length + 1 + 1 := by simp
    rw [h4len] at h4
    have h4eq : List.replicate n (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB) =
        repTrueHead n :: repTrueTail n lB := by
      cases n <;> simp [repTrueHead, repTrueTail, List.replicate_succ]
    simp only [List.cons_append]
    rw [h4eq]
    have h4' : runOracle (padDecider code cP dP K D hK hD) O (out1.length + 1 + 1)
        { state := padToFin (.p4BackSep j)
          work := { left := out1.reverse ++
                      (TapeSymbol.blank ::
                        repTrueHead n :: repTrueTail n lB),
                    head := TapeSymbol.bit false,
                    right := TapeSymbol.bit true :: rB1.tail.tail }
          qBuf := q } =
        { state := padToFin (.p4Restore j)
          work := { left := repTrueTail n lB,
                    head := repTrueHead n,
                    right := TapeSymbol.blank :: ((out ++ blockSyms n 0) ++ rB1.tail.tail) }
          qBuf := q } := by
      have hblk : out1 ++ TapeSymbol.bit false :: TapeSymbol.bit true :: rB1.tail.tail =
          out ++ (blockSyms n 0 ++ rB1.tail.tail) := by
        simp [out1, blockSyms, List.append_assoc]
      simpa [tapeLeftSyms, List.reverse_cons, List.append_assoc, hblk] using h4
    rw [h4']
    -- 5. p4Restore restores `1^n` to `0^n` and steps right -> p4Start (j+1) / p4Erase
    have h5 := pad_p4_restore (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD) O j n lB
      (TapeSymbol.blank :: ((out ++ blockSyms n 0) ++ rB1.tail.tail)) q
    cases n with
    | zero => exact h5
    | succ m' => exact h5

/-- Concatenated tape encoding of a list of counter digits `ds`. -/
private def blocksSyms (n : Nat) (ds : List Nat) : List TapeSymbol :=
  ds.flatMap (blockSyms n)

private theorem allBit_blocksSyms (n : Nat) (ds : List Nat) : allBit (blocksSyms n ds) := by
  induction ds with
  | nil => exact allBit_nil
  | cons d ds ih =>
    simp only [blocksSyms, List.flatMap_cons]
    exact allBit_append (allBit_blockSyms n d) ih

-- All `D` rounds of Phase 4 + `p4Erase`.
private theorem pad_phase4 {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (n : Nat) (q : Bitstring) :
    ∃ t lB rB, t ≤ D * (6 * n * n + (4 * D + 10) * n * n + (8 * D + 15) * n + 4 * D + 20) + n + 1 ∧
      allBlank rB ∧
      runOracle (padDecider code cP dP K D hK hD) O t
        { state := padToFin (.p4Start ⟨0, by omega⟩)
          work := tapeAt [TapeSymbol.blank]
            (List.replicate n (TapeSymbol.bit false) ++ [TapeSymbol.blank])
          qBuf := q } =
      { state := padToFin (.p5Emit ⟨0, by omega⟩)
        work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n (List.replicate D 0) ++ rB)
        qBuf := q } := by
  -- Loop from round `j` to `D`
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D) (out rB : List TapeSymbol)
      (_hout : allBit out) (_hrB : allBlank rB) (_hlen : out.length ≤ (D - rem) * (2 * n + 2)),
      ∃ t rB', t ≤ rem * (6 * n * n + 4 * D * (n + 1) * (n + 1) + 12 * n + 10) ∧ allBlank rB' ∧
        runOracle (padDecider code cP dP K D hK hD) O t
          { state := if h : D - rem < D then padToFin (.p4Start ⟨D - rem, h⟩) else padToFin .p4Erase
            work := tapeAt [TapeSymbol.blank]
              (List.replicate n (TapeSymbol.bit false) ++ TapeSymbol.blank :: (out ++ rB))
            qBuf := q } =
        { state := padToFin .p4Erase
          work := tapeAt [TapeSymbol.blank]
            (List.replicate n (TapeSymbol.bit false) ++ TapeSymbol.blank ::
              ((out ++ blocksSyms n (List.replicate rem 0)) ++ rB'))
          qBuf := q } := by
    intro rem
    induction rem with
    | zero =>
      intro _ out rB _ hrB _
      refine ⟨0, rB, by omega, hrB, ?_⟩
      simp [runOracle, blocksSyms]
    | succ rem ih =>
      intro hrem out rB hout hrB hlen
      have hlt : D - (rem + 1) < D := by omega
      let j : Fin D := ⟨D - (rem + 1), hlt⟩
      obtain ⟨t1, rB1, ht1, hrB1, hrnd⟩ :=
        pad_p4_round (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD) O j n [] out rB hout hrB q
      have hout1 : allBit (out ++ blockSyms n 0) := allBit_append hout (allBit_blockSyms n 0)
      have hout1Len : (out ++ blockSyms n 0).length ≤ (D - rem) * (2 * n + 2) := by
        rw [List.length_append, blockSyms_length n 0 (Nat.zero_le n)]
        have hstep : (D - (rem + 1)) * (2 * n + 2) + (2 * n + 2) = (D - rem) * (2 * n + 2) := by
          have : D - rem = (D - (rem + 1)) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨t2, rB2, ht2, hrB2, hrest⟩ :=
        ih (by omega) (out ++ blockSyms n 0) rB1 hout1 hrB1 hout1Len
      refine ⟨t1 + t2, rB2, ?_, hrB2, ?_⟩
      · have hmulOut : out.length ≤ D * (2 * n + 2) := by
          have h1 : D - (rem + 1) ≤ D := by omega
          have := Nat.mul_le_mul_right (2 * n + 2) h1
          omega
        have h2out : (2 * n + 2) * out.length ≤ 4 * D * (n + 1) * (n + 1) := by
          have h1 : (2 * n + 2) * out.length ≤ (2 * n + 2) * (D * (2 * n + 2)) :=
            Nat.mul_le_mul_left (2 * n + 2) hmulOut
          have h2 : (2 * n + 2) * (D * (2 * n + 2)) = 4 * D * (n + 1) * (n + 1) := by
            have ha : (2 * n + 2) = 2 * (n + 1) := by omega
            rw [ha]
            have hb : 2 * (n + 1) * (D * (2 * (n + 1))) = 4 * D * (n + 1) * (n + 1) := by
              rw [Nat.mul_left_comm (2 * (n + 1)) D (2 * (n + 1))]
              have hc : 2 * (n + 1) * (2 * (n + 1)) = 4 * ((n + 1) * (n + 1)) := by
                rw [Nat.mul_assoc 2 (n + 1) (2 * (n + 1)),
                    Nat.mul_left_comm (n + 1) 2 (n + 1),
                    ← Nat.mul_assoc 2 2]
              rw [hc, ← Nat.mul_assoc, Nat.mul_comm D 4, ← Nat.mul_assoc]
            exact hb
          omega
        have ht1Bound : t1 ≤ 6 * n * n + 4 * D * (n + 1) * (n + 1) + 12 * n + 10 := by
          have hExpand : n * (6 * n + 2 * out.length + 7) + 2 * out.length + 5 * n + 6 =
              6 * n * n + (2 * n + 2) * out.length + 12 * n + 6 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have h2o : n * (2 * out.length) = 2 * n * out.length := by
              rw [← Nat.mul_assoc, Nat.mul_comm n 2]
            have h6n : n * (6 * n) = 6 * n * n := by
              rw [← Nat.mul_assoc, Nat.mul_comm n 6]
            have h7n : n * 7 = 7 * n := Nat.mul_comm n 7
            omega
          omega
        have hstepRem : (rem + 1) * (6 * n * n + 4 * D * (n + 1) * (n + 1) + 12 * n + 10) =
            rem * (6 * n * n + 4 * D * (n + 1) * (n + 1) + 12 * n + 10) +
              (6 * n * n + 4 * D * (n + 1) * (n + 1) + 12 * n + 10) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [hlt, ↓reduceDIte]
        rw [runOracle_add, hrnd]
        have hnext : padToFin (H := (padHdr code cP dP).length) (D := D) (K := K)
                       (if hj : j.val + 1 < D then .p4Start ⟨j.val + 1, hj⟩ else .p4Erase) =
                     (if h : D - rem < D then padToFin (.p4Start ⟨D - rem, h⟩) else padToFin .p4Erase) := by
          have hjEq : j.val + 1 = D - rem := by simp [j]; omega
          by_cases h : D - rem < D
          · have hj : j.val + 1 < D := by omega
            simp only [h, hj, ↓reduceDIte]
            congr 2; exact Fin.ext hjEq
          · have hj : ¬(j.val + 1 < D) := by omega
            simp only [h, hj, ↓reduceDIte]
        rw [hnext, hrest]
        simp [blocksSyms, List.replicate_succ, List.append_assoc]
  obtain ⟨t1, rB1, ht1, hrB1, hdone⟩ := hloop D (Nat.le_refl D) [] [] allBit_nil allBlank_nil (by simp)
  have hDpos : 0 < D := by omega
  simp only [Nat.sub_self, hDpos, ↓reduceDIte, List.nil_append] at hdone
  -- Erase `0^n` and cross separator blank
  have herase : ∀ (m : Nat) (l rest : List TapeSymbol),
      runOracle (padDecider code cP dP K D hK hD) O (m + 1)
        { state := padToFin .p4Erase
          work := tapeAt l (List.replicate m (TapeSymbol.bit false) ++ TapeSymbol.blank :: rest)
          qBuf := q } =
      { state := padToFin (.p5Emit ⟨0, by omega⟩)
        work := tapeAt (TapeSymbol.blank :: List.replicate m TapeSymbol.blank ++ l) rest
        qBuf := q } := by
    intro m
    induction m with
    | zero =>
      intro l rest
      simp only [List.replicate_zero, List.nil_append, runOracle]
      rw [pad_step O .p4Erase (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases rest <;> rfl
    | succ m ihm =>
      intro l rest
      have hlen : m + 1 + 1 = 1 + (m + 1) := by omega
      rw [hlen, runOracle_add]
      have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
          { state := padToFin .p4Erase
            work := tapeAt l (List.replicate (m + 1) (TapeSymbol.bit false) ++ TapeSymbol.blank :: rest)
            qBuf := q } =
          { state := padToFin .p4Erase
            work := tapeAt (TapeSymbol.blank :: l)
              (List.replicate m (TapeSymbol.bit false) ++ TapeSymbol.blank :: rest)
            qBuf := q } := by
        simp only [runOracle, List.replicate_succ, List.cons_append]
        rw [pad_step O .p4Erase (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux]
        cases m <;> rfl
      rw [h1, ihm (TapeSymbol.blank :: l) rest]
      congr 2
      have hrepB : List.replicate m TapeSymbol.blank ++ TapeSymbol.blank :: l =
          List.replicate (m + 1) TapeSymbol.blank ++ l := by
        clear ihm h1 hlen
        induction m with
        | zero => rfl
        | succ k ihk =>
          simp only [List.replicate_succ, List.cons_append] at ihk ⊢
          rw [ihk]
      simp only [List.cons_append, hrepB]
  refine ⟨t1 + (n + 1), List.replicate n TapeSymbol.blank ++ [TapeSymbol.blank], rB1, ?_, hrB1, ?_⟩
  · have hquad : 4 * D * (n + 1) * (n + 1) = 4 * D * n * n + 8 * D * n + 4 * D := by
      have h1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [Nat.mul_assoc (4 * D) (n + 1) (n + 1), h1]
      simp only [Nat.mul_add, Nat.mul_one]
      have h2 : 4 * D * (n * n) = 4 * D * n * n := (Nat.mul_assoc (4 * D) n n).symm
      have h3 : 4 * D * (2 * n) = 8 * D * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm (4 * D) 2, ← Nat.mul_assoc]
      omega
    have hstep1 : 6 * n * n + 4 * D * (n + 1) * (n + 1) + 12 * n + 10 ≤
        6 * n * n + (4 * D + 10) * n * n + (8 * D + 15) * n + 4 * D + 20 := by
      have h4 : (4 * D + 10) * n * n = 4 * D * n * n + 10 * n * n := by
        simp only [Nat.add_mul]
      have h5 : (8 * D + 15) * n = 8 * D * n + 15 * n := by
        simp only [Nat.add_mul]
      omega
    have hmul := Nat.mul_le_mul_left D hstep1
    omega
  · rw [runOracle_add]
    have htail : List.replicate n (TapeSymbol.bit false) ++ [TapeSymbol.blank] =
        List.replicate n (TapeSymbol.bit false) ++ TapeSymbol.blank :: [] := rfl
    rw [htail, hdone, herase]
    simp

-- Phase 5a: emit `K` `true`s in `K` steps without moving the work tape.
private theorem pad_p5_emit {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (w : Tape) (k : Nat) (hk : k ≤ K) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O k
      { state := if h : K - k < K then padToFin (.p5Emit ⟨K - k, h⟩) else padToFin .p5Inc0
        work := w
        qBuf := q } =
    { state := padToFin .p5Inc0
      work := w
      qBuf := q ++ List.replicate k true } := by
  induction k generalizing q with
  | zero => simp [runOracle]
  | succ k ih =>
    have hlt : K - (k + 1) < K := by omega
    simp only [hlt, ↓reduceDIte]
    have hstep : runOracle (padDecider code cP dP K D hK hD) O (k + 1)
        { state := padToFin (.p5Emit ⟨K - (k + 1), hlt⟩)
          work := w
          qBuf := q } =
        runOracle (padDecider code cP dP K D hK hD) O k
          { state := if h : K - k < K then padToFin (.p5Emit ⟨K - k, h⟩) else padToFin .p5Inc0
            work := w
            qBuf := q ++ [true] } := by
      simp only [runOracle]
      rw [pad_step O (.p5Emit ⟨K - (k + 1), hlt⟩) (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape_stay_self]
      have hidx : K - (k + 1) + 1 = K - k := by omega
      by_cases hnext : K - k < K
      · have hnext' : K - (k + 1) + 1 < K := by omega
        simp only [hnext, hnext', ↓reduceDIte]
        have hfin : (⟨K - (k + 1) + 1, hnext'⟩ : Fin K) = ⟨K - k, hnext⟩ := Fin.ext hidx
        rw [hfin]
      · have hnext' : ¬(K - (k + 1) + 1 < K) := by omega
        simp only [hnext, hnext', ↓reduceDIte]
    rw [hstep, ih (by omega) (q ++ [true])]
    congr 1
    simp [List.replicate_succ, List.append_assoc]

-- Phase 5b: `p5Inc0` scans right past `v` pairs of `11`.
private theorem pad_p5_scanOnes {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (v : Nat) (l rest : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (2 * v)
      { state := padToFin .p5Inc0
        work := tapeAt l (List.replicate (2 * v) (TapeSymbol.bit true) ++ rest)
        qBuf := q } =
    { state := padToFin .p5Inc0
      work := tapeAt (List.replicate (2 * v) (TapeSymbol.bit true) ++ l) rest
      qBuf := q } := by
  induction v generalizing l with
  | zero => simp [runOracle]
  | succ v ih =>
    have hlen : 2 * (v + 1) = 2 + 2 * v := by omega
    rw [hlen, runOracle_add]
    have h2 : runOracle (padDecider code cP dP K D hK hD) O 2
        { state := padToFin .p5Inc0
          work := tapeAt l (TapeSymbol.bit true :: TapeSymbol.bit true ::
            (List.replicate (2 * v) (TapeSymbol.bit true) ++ rest))
          qBuf := q } =
        { state := padToFin .p5Inc0
          work := tapeAt (TapeSymbol.bit true :: TapeSymbol.bit true :: l)
            (List.replicate (2 * v) (TapeSymbol.bit true) ++ rest)
          qBuf := q } := by
      simp only [runOracle]
      rw [pad_step O .p5Inc0 (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape, tapeAt]
      rw [pad_step O .p5Inc0T (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases (List.replicate (2 * v) (TapeSymbol.bit true) ++ rest) <;> rfl
    have hrep : List.replicate (2 + 2 * v) (TapeSymbol.bit true) =
        TapeSymbol.bit true :: TapeSymbol.bit true :: List.replicate (2 * v) (TapeSymbol.bit true) := by
      have : 2 + 2 * v = (2 * v + 1) + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ]
    rw [hrep]
    simp only [List.cons_append]
    rw [h2, ih (TapeSymbol.bit true :: TapeSymbol.bit true :: l)]
    congr 2
    clear ih h2 hrep
    induction (2 * v) with
    | zero => rfl
    | succ m ihm =>
      simp only [List.replicate_succ, List.cons_append] at ihm ⊢
      rw [ihm]

private abbrev tapeLeftRepTrueOdd (n : Nat) (lHead : TapeSymbol) (lRest r : List TapeSymbol) : Tape :=
  match n with
  | 0 => { left := lRest, head := lHead, right := r }
  | m + 1 => { left := List.replicate (2 * m + 1) (TapeSymbol.bit true) ++ (lHead :: lRest),
               head := TapeSymbol.bit true, right := r }

-- Phase 5c: `p5ResetL` resets `n` pairs of `11` to `00` going left, stopping at `blank` or `01`.
private theorem pad_p5_resetLoop {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (n : Nat) (lHead : TapeSymbol) (lRest r : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (4 * n)
      { state := padToFin .p5ResetL
        work := tapeLeftRepTrueOdd n lHead lRest r
        qBuf := q } =
    { state := padToFin .p5ResetL
      work := { left := lRest, head := lHead,
                right := List.replicate (2 * n) (TapeSymbol.bit false) ++ r }
      qBuf := q } := by
  induction n generalizing r with
  | zero => simp [runOracle, tapeLeftRepTrueOdd]
  | succ m ih =>
    have hlen : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hlen, runOracle_add]
    have h4 : runOracle (padDecider code cP dP K D hK hD) O 4
        { state := padToFin .p5ResetL
          work := tapeLeftRepTrueOdd (m + 1) lHead lRest r
          qBuf := q } =
        { state := padToFin .p5ResetL
          work := tapeLeftRepTrueOdd m lHead lRest (TapeSymbol.bit false :: TapeSymbol.bit false :: r)
          qBuf := q } := by
      simp only [runOracle, tapeLeftRepTrueOdd, List.replicate_succ, List.cons_append]
      rw [pad_step O .p5ResetL (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape]
      rw [pad_step O .p5ResetL2 (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape]
      rw [pad_step O .p5ResetW0 (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux, moveTape]
      rw [pad_step O .p5ResetL1 (fun h => by cases h) (fun h => by cases h)]
      simp only [padTransAux]
      cases m <;> rfl
    rw [h4, ih (TapeSymbol.bit false :: TapeSymbol.bit false :: r)]
    congr 2
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    clear ih h4 h2 hlen
    induction (2 * m) with
    | zero => rfl
    | succ k ihk =>
      simp only [List.replicate_succ, List.cons_append] at ihk ⊢
      rw [ihk]

-- Phase 5d: `p5Skip0` scans right past `blockSyms n 0 = 0^(2n) 01` into `p5Inc0`.
private theorem pad_p5_skipBlock {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (n : Nat) (l rest : List TapeSymbol) (q : Bitstring) :
    runOracle (padDecider code cP dP K D hK hD) O (2 * n + 2)
      { state := padToFin .p5Skip0
        work := tapeAt l (blockSyms n 0 ++ rest)
        qBuf := q } =
    { state := padToFin .p5Inc0
      work := tapeAt ((blockSyms n 0).reverse ++ l) rest
      qBuf := q } := by
  have hzeros : ∀ (m : Nat) (l0 r0 : List TapeSymbol),
      runOracle (padDecider code cP dP K D hK hD) O (2 * m)
        { state := padToFin .p5Skip0
          work := tapeAt l0 (List.replicate (2 * m) (TapeSymbol.bit false) ++ r0)
          qBuf := q } =
      { state := padToFin .p5Skip0
        work := tapeAt (List.replicate (2 * m) (TapeSymbol.bit false) ++ l0) r0
        qBuf := q } := by
    intro m
    induction m with
    | zero => intro l0 r0; simp [runOracle]
    | succ m ihm =>
      intro l0 r0
      have hlen : 2 * (m + 1) = 2 + 2 * m := by omega
      rw [hlen, runOracle_add]
      have hrep : List.replicate (2 + 2 * m) (TapeSymbol.bit false) =
          TapeSymbol.bit false :: TapeSymbol.bit false :: List.replicate (2 * m) (TapeSymbol.bit false) := by
        have : 2 + 2 * m = (2 * m + 1) + 1 := by omega
        rw [this, List.replicate_succ, List.replicate_succ]
      rw [hrep]
      simp only [List.cons_append]
      have h2 : runOracle (padDecider code cP dP K D hK hD) O 2
          { state := padToFin .p5Skip0
            work := tapeAt l0 (TapeSymbol.bit false :: TapeSymbol.bit false ::
              (List.replicate (2 * m) (TapeSymbol.bit false) ++ r0))
            qBuf := q } =
          { state := padToFin .p5Skip0
            work := tapeAt (TapeSymbol.bit false :: TapeSymbol.bit false :: l0)
              (List.replicate (2 * m) (TapeSymbol.bit false) ++ r0)
            qBuf := q } := by
        simp only [runOracle]
        rw [pad_step O .p5Skip0 (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux, moveTape, tapeAt]
        rw [pad_step O .p5Skip0F (fun h => by cases h) (fun h => by cases h)]
        simp only [padTransAux]
        cases (List.replicate (2 * m) (TapeSymbol.bit false) ++ r0) <;> rfl
      rw [h2, ihm (TapeSymbol.bit false :: TapeSymbol.bit false :: l0) r0]
      congr 2
      clear ihm h2 hrep
      induction (2 * m) with
      | zero => rfl
      | succ k ihk =>
        simp only [List.replicate_succ, List.cons_append] at ihk ⊢
        rw [ihk]
  have hblk : blockSyms n 0 =
      List.replicate (2 * n) (TapeSymbol.bit false) ++ [TapeSymbol.bit false, TapeSymbol.bit true] := by
    simp [blockSyms]
  rw [hblk, List.append_assoc, runOracle_add, hzeros n l _]
  have h2 : runOracle (padDecider code cP dP K D hK hD) O 2
      { state := padToFin .p5Skip0
        work := tapeAt (List.replicate (2 * n) (TapeSymbol.bit false) ++ l)
          ([TapeSymbol.bit false, TapeSymbol.bit true] ++ rest)
        qBuf := q } =
      { state := padToFin .p5Inc0
        work := tapeAt (TapeSymbol.bit true :: TapeSymbol.bit false ::
          List.replicate (2 * n) (TapeSymbol.bit false) ++ l) rest
        qBuf := q } := by
    simp only [runOracle, List.cons_append, List.nil_append]
    rw [pad_step O .p5Skip0 (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux, moveTape, tapeAt]
    rw [pad_step O .p5Skip0F (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux]
    cases rest <;> rfl
  rw [h2]
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- Little-endian base-`(n + 1)` value of a digit list `ds`. -/
private def counterVal (n : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => v + (n + 1) * counterVal n vs

private theorem counterVal_lt (n : Nat) (ds : List Nat) (hds : ∀ v ∈ ds, v ≤ n) :
    counterVal n ds < (n + 1) ^ ds.length := by
  induction ds with
  | nil => simp [counterVal]
  | cons v vs ih =>
    have hv : v ≤ n := hds v List.mem_cons_self
    have hvs : ∀ u ∈ vs, u ≤ n := fun u hu => hds u (List.mem_cons_of_mem v hu)
    have hsub := ih hvs
    simp only [counterVal, List.length_cons, Nat.pow_succ]
    have hmul : (n + 1) * (counterVal n vs + 1) ≤ (n + 1) ^ vs.length * (n + 1) := by
      rw [Nat.mul_comm (n + 1)]
      exact Nat.mul_le_mul_right (n + 1) hsub
    have hadd : (n + 1) * (counterVal n vs + 1) = (n + 1) * counterVal n vs + (n + 1) := by
      simp [Nat.mul_add]
    omega

private theorem counterVal_replicate_zero (n D : Nat) :
    counterVal n (List.replicate D 0) = 0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp [List.replicate_succ, counterVal, ih]

/-- Left boundary invariant for `p5Inc0`: immediately to the left is either `blank`
or the `01` separator of a preceding all-bit prefix. -/
private def leftBoundary (lB lBits : List TapeSymbol) : Prop :=
  allBit lBits ∧ (lBits = [] ∨ ∃ pref, lBits = TapeSymbol.bit true :: TapeSymbol.bit false :: pref)

-- Phase 5e: one counter increment step starting at `p5Inc0` on `ds` with left prefix `lBits`.
private theorem pad_p5_inc {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (n : Nat) (ds : List Nat) (hds : ∀ v ∈ ds, v ≤ n)
    (lB lBits rB : List TapeSymbol) (hlb : leftBoundary lB lBits) (hrB : allBlank rB) (q : Bitstring) :
    (counterVal n ds + 1 < (n + 1) ^ ds.length →
      ∃ ds' t, ds'.length = ds.length ∧ (∀ v ∈ ds', v ≤ n) ∧
        counterVal n ds' = counterVal n ds + 1 ∧
        t ≤ ds.length * (10 * n + 12) + lBits.length + 10 ∧
        runOracle (padDecider code cP dP K D hK hD) O t
          { state := padToFin .p5Inc0
            work := tapeAt (lBits ++ TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
            qBuf := q } =
        { state := padToFin (.p5Emit ⟨0, by omega⟩)
          work := tapeAt (TapeSymbol.blank :: lB) ((lBits.reverse ++ blocksSyms n ds') ++ rB)
          qBuf := q }) ∧
    (counterVal n ds + 1 = (n + 1) ^ ds.length →
      ∃ t, t ≤ ds.length * (10 * n + 12) + 2 ∧
        (runOracle (padDecider code cP dP K D hK hD) O t
          { state := padToFin .p5Inc0
            work := tapeAt (lBits ++ TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
            qBuf := q }).state = padToFin .p5Query ∧
        (runOracle (padDecider code cP dP K D hK hD) O t
          { state := padToFin .p5Inc0
            work := tapeAt (lBits ++ TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
            qBuf := q }).qBuf = q) := by
  induction ds generalizing lBits with
  | nil =>
    constructor
    · intro hlt; simp [counterVal] at hlt
    · intro _
      refine ⟨1, by omega, ?_, ?_⟩
      · simp only [blocksSyms, List.flatMap_nil, List.nil_append, runOracle]
        have ⟨hh, _⟩ := allBlank_head (l := lBits ++ TapeSymbol.blank :: lB) hrB
        rw [pad_step O .p5Inc0 (fun h => by cases h) (fun h => by cases h)]
        rw [hh]
        rfl
      · simp only [blocksSyms, List.flatMap_nil, List.nil_append, runOracle]
        have ⟨hh, _⟩ := allBlank_head (l := lBits ++ TapeSymbol.blank :: lB) hrB
        rw [pad_step O .p5Inc0 (fun h => by cases h) (fun h => by cases h)]
        rw [hh]
        rfl
  | cons v vs ih =>
    have hv : v ≤ n := hds v List.mem_cons_self
    have hvs : ∀ u ∈ vs, u ≤ n := fun u hu => hds u (List.mem_cons_of_mem v hu)
    by_cases hltV : v < n
    · -- No carry: flip first `00` to `11` and rewind!
      have hNotFull : counterVal n (v :: vs) + 1 < (n + 1) ^ (v :: vs).length := by
        have hsub := counterVal_lt n vs hvs
        simp only [counterVal, List.length_cons, Nat.pow_succ]
        have hmul : (n + 1) * (counterVal n vs + 1) ≤ (n + 1) ^ vs.length * (n + 1) := by
          rw [Nat.mul_comm (n + 1)]
          exact Nat.mul_le_mul_right (n + 1) hsub
        have hadd : (n + 1) * (counterVal n vs + 1) = (n + 1) * counterVal n vs + (n + 1) := by
          simp [Nat.mul_add]
        omega
      constructor
      · intro _
        let restAfter := List.replicate (2 * (n - (v + 1))) (TapeSymbol.bit false) ++
          [TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB)
        have hblkSplit : blocksSyms n (v :: vs) ++ rB =
            List.replicate (2 * v) (TapeSymbol.bit true) ++
            (TapeSymbol.bit false :: TapeSymbol.bit false :: restAfter) := by
          simp only [blocksSyms, List.flatMap_cons, blockSyms, restAfter, List.append_assoc]
          congr 1
          have h2 : 2 * (n - v) = (2 * (n - (v + 1)) + 1) + 1 := by omega
          rw [h2, List.replicate_succ, List.replicate_succ]
          simp [List.cons_append, List.append_assoc]
        let prevBits := List.replicate (2 * v) (TapeSymbol.bit true) ++ lBits
        have hprevBit : allBit prevBits := allBit_append (allBit_replicate (2 * v) true) hlb.1
        have hprevLen : prevBits.length = 2 * v + lBits.length := by simp [prevBits]
        let tTotal := 2 * v + 3 + (prevBits.length + 1)
        refine ⟨(v + 1) :: vs, tTotal, rfl, ?_, ?_, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hm
          · omega
          · exact hvs u hm
        · simp [counterVal]; omega
        · dsimp only [tTotal]
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · rw [hblkSplit]
          dsimp only [tTotal]
          rw [runOracle_add _ _ (2 * v + 3) (prevBits.length + 1),
              runOracle_add _ _ (2 * v) 3]
          rw [pad_p5_scanOnes O v (lBits ++ TapeSymbol.blank :: lB) _ q]
          have h3 : runOracle (padDecider code cP dP K D hK hD) O 3
              { state := padToFin .p5Inc0
                work := tapeAt (prevBits ++ TapeSymbol.blank :: lB)
                  (TapeSymbol.bit false :: TapeSymbol.bit false :: restAfter)
                qBuf := q } =
              { state := padToFin .p5Rewind
                work := tapeLeftSyms prevBits lB (TapeSymbol.bit true :: TapeSymbol.bit true :: restAfter)
                qBuf := q } := by
            simp only [runOracle]
            rw [pad_step O .p5Inc0 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape, tapeAt]
            rw [pad_step O .p5Inc0F (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape]
            rw [pad_step O .p5Set1 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux]
            clear hprevBit hprevLen
            cases prevBits <;> rfl
          have hassoc : List.replicate (2 * v) (TapeSymbol.bit true) ++ (lBits ++ TapeSymbol.blank :: lB) =
              prevBits ++ TapeSymbol.blank :: lB := by simp [prevBits, List.append_assoc]
          rw [hassoc, h3]
          rw [pad_scanLeft_bits (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD)
            O .p5Rewind (.p5Emit ⟨0, by omega⟩) (fun h => by cases h) (fun h => by cases h)
            (fun b => by rfl) (by rfl) prevBits hprevBit lB _ q]
          congr 2
          have hprevRev : prevBits.reverse = lBits.reverse ++ List.replicate (2 * v) (TapeSymbol.bit true) := by
            simp [prevBits, List.reverse_append, List.reverse_replicate]
          rw [hprevRev]
          have hrep : List.replicate (2 * (v + 1)) (TapeSymbol.bit true) =
              List.replicate (2 * v) (TapeSymbol.bit true) ++ [TapeSymbol.bit true, TapeSymbol.bit true] := by
            have h2 : 2 * (v + 1) = (2 * v + 1) + 1 := by omega
            rw [h2]
            clear ih h3 hblkSplit h2
            induction (2 * v) with
            | zero => rfl
            | succ k ihk =>
              simp only [List.replicate_succ, List.cons_append] at ihk ⊢
              rw [ihk]
          have hnewBlk : blocksSyms n ((v + 1) :: vs) ++ rB =
              List.replicate (2 * v) (TapeSymbol.bit true) ++
              (TapeSymbol.bit true :: TapeSymbol.bit true :: restAfter) := by
            simp only [blocksSyms, List.flatMap_cons, blockSyms, restAfter, hrep,
              List.append_assoc, List.cons_append, List.nil_append]
          rw [List.append_assoc lBits.reverse (blocksSyms n ((v + 1) :: vs)) rB, hnewBlk, List.append_assoc]
      · intro hfull; omega
    · -- Carry: `v = n`! Reset this block to `0` and propagate to `vs`.
      have hvEq : v = n := by omega
      subst v
      have hblkFull : blocksSyms n (n :: vs) ++ rB =
          List.replicate (2 * n) (TapeSymbol.bit true) ++
          ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB)) := by
        simp [blocksSyms, blockSyms, List.append_assoc]
      -- Compute steps to scan `1^(2n)`, hit `01`, reset `1^(2n) -> 0^(2n)`, skip `blockSyms n 0` -> `p5Inc0` on `vs`
      have hcarryStep : ∃ tC, tC ≤ 8 * n + 10 ∧
          runOracle (padDecider code cP dP K D hK hD) O tC
            { state := padToFin .p5Inc0
              work := tapeAt (lBits ++ TapeSymbol.blank :: lB) (blocksSyms n (n :: vs) ++ rB)
              qBuf := q } =
          { state := padToFin .p5Inc0
            work := tapeAt (((blockSyms n 0).reverse ++ lBits) ++ TapeSymbol.blank :: lB)
              (blocksSyms n vs ++ rB)
            qBuf := q } := by
        rw [hblkFull]
        -- Case split on `lBits = []` vs `lBits = bit true :: bit false :: pref`
        rcases hlb.2 with rfl | ⟨pref, rfl⟩
        · -- Block 0: left boundary is `blank :: lB`
          refine ⟨2 * n + 3 + 4 * n + 1 + (2 * n + 2), by omega, ?_⟩
          rw [runOracle_add _ _ (2 * n + 3 + 4 * n + 1) (2 * n + 2),
              runOracle_add _ _ (2 * n + 3 + 4 * n) 1,
              runOracle_add _ _ (2 * n + 3) (4 * n),
              runOracle_add _ _ (2 * n) 3]
          rw [pad_p5_scanOnes O n ([] ++ TapeSymbol.blank :: lB) _ q]
          have h3 : runOracle (padDecider code cP dP K D hK hD) O 3
              { state := padToFin .p5Inc0
                work := tapeAt (List.replicate (2 * n) (TapeSymbol.bit true) ++ (TapeSymbol.blank :: lB))
                  ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB))
                qBuf := q } =
              { state := padToFin .p5ResetL
                work := tapeLeftRepTrueOdd n TapeSymbol.blank lB
                  ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB))
                qBuf := q } := by
            simp only [runOracle, List.cons_append, List.nil_append]
            rw [pad_step O .p5Inc0 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape, tapeAt]
            rw [pad_step O .p5Inc0F (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape]
            rw [pad_step O .p5ResetSkip0 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, tapeLeftRepTrueOdd]
            clear ih hvs hds hv hltV hblkFull
            cases n with
            | zero => rfl
            | succ m =>
              have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              rw [h2, List.replicate_succ, List.cons_append]
              rfl
          simp only [List.nil_append]
          rw [h3]
          rw [pad_p5_resetLoop O n TapeSymbol.blank lB _ q]
          have h1 : runOracle (padDecider code cP dP K D hK hD) O 1
              { state := padToFin .p5ResetL
                work := { left := lB, head := TapeSymbol.blank,
                          right := List.replicate (2 * n) (TapeSymbol.bit false) ++
                            ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB)) }
                qBuf := q } =
              { state := padToFin .p5Skip0
                work := tapeAt (TapeSymbol.blank :: lB) (blockSyms n 0 ++ (blocksSyms n vs ++ rB))
                qBuf := q } := by
            simp only [runOracle]
            rw [pad_step O .p5ResetL (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, blockSyms, List.replicate_zero, List.nil_append, Nat.sub_zero,
              List.append_assoc]
            cases n <;> rfl
          rw [h1, pad_p5_skipBlock O n (TapeSymbol.blank :: lB) (blocksSyms n vs ++ rB) q]
          simp
        · -- Block j > 0: left boundary is `bit true :: bit false :: pref ++ blank :: lB`
          refine ⟨2 * n + 3 + 4 * n + 3 + (2 * n + 2), by omega, ?_⟩
          rw [runOracle_add _ _ (2 * n + 3 + 4 * n + 3) (2 * n + 2),
              runOracle_add _ _ (2 * n + 3 + 4 * n) 3,
              runOracle_add _ _ (2 * n + 3) (4 * n),
              runOracle_add _ _ (2 * n) 3]
          rw [pad_p5_scanOnes O n ((TapeSymbol.bit true :: TapeSymbol.bit false :: pref) ++ TapeSymbol.blank :: lB) _ q]
          have h3 : runOracle (padDecider code cP dP K D hK hD) O 3
              { state := padToFin .p5Inc0
                work := tapeAt (List.replicate (2 * n) (TapeSymbol.bit true) ++
                  (TapeSymbol.bit true :: TapeSymbol.bit false :: pref ++ TapeSymbol.blank :: lB))
                  ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB))
                qBuf := q } =
              { state := padToFin .p5ResetL
                work := tapeLeftRepTrueOdd n (TapeSymbol.bit true)
                  (TapeSymbol.bit false :: pref ++ TapeSymbol.blank :: lB)
                  ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB))
                qBuf := q } := by
            simp only [runOracle, List.cons_append, List.nil_append]
            rw [pad_step O .p5Inc0 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape, tapeAt]
            rw [pad_step O .p5Inc0F (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape]
            rw [pad_step O .p5ResetSkip0 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, tapeLeftRepTrueOdd]
            clear ih hvs hds hv hltV hblkFull
            cases n with
            | zero => rfl
            | succ m =>
              have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              rw [h2, List.replicate_succ, List.cons_append]
              rfl
          simp only [List.cons_append] at h3 ⊢
          rw [h3]
          rw [pad_p5_resetLoop O n (TapeSymbol.bit true) (TapeSymbol.bit false :: (pref ++ TapeSymbol.blank :: lB)) _ q]
          have h3b : runOracle (padDecider code cP dP K D hK hD) O 3
              { state := padToFin .p5ResetL
                work := { left := TapeSymbol.bit false :: (pref ++ TapeSymbol.blank :: lB),
                          head := TapeSymbol.bit true,
                          right := List.replicate (2 * n) (TapeSymbol.bit false) ++
                            ([TapeSymbol.bit false, TapeSymbol.bit true] ++ (blocksSyms n vs ++ rB)) }
                qBuf := q } =
              { state := padToFin .p5Skip0
                work := tapeAt (TapeSymbol.bit true :: TapeSymbol.bit false :: (pref ++ TapeSymbol.blank :: lB))
                  (blockSyms n 0 ++ (blocksSyms n vs ++ rB))
                qBuf := q } := by
            simp only [runOracle]
            rw [pad_step O .p5ResetL (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape]
            rw [pad_step O .p5ResetL2 (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, moveTape]
            rw [pad_step O .p5SkipStep (fun h => by cases h) (fun h => by cases h)]
            simp only [padTransAux, blockSyms, List.replicate_zero, List.nil_append, Nat.sub_zero,
              List.append_assoc]
            cases n <;> rfl
          simp only [List.nil_append]
          simp only [List.cons_append, List.nil_append] at h3b
          rw [h3b, pad_p5_skipBlock O n (TapeSymbol.bit true :: TapeSymbol.bit false :: (pref ++ TapeSymbol.blank :: lB))
            (blocksSyms n vs ++ rB) q]
          simp [List.append_assoc]
      obtain ⟨tC, htC, hC⟩ := hcarryStep
      let lBits' := (blockSyms n 0).reverse ++ lBits
      have hlb' : leftBoundary lB lBits' := by
        constructor
        · exact allBit_append (allBit_reverse (allBit_blockSyms n 0)) hlb.1
        · right
          refine ⟨List.replicate (2 * n) (TapeSymbol.bit false) ++ lBits, ?_⟩
          simp [lBits', blockSyms, List.reverse_append, List.reverse_replicate, List.append_assoc]
      have hsub := ih hvs lBits' hlb'
      constructor
      · intro hlt
        have hltSub : counterVal n vs + 1 < (n + 1) ^ vs.length := by
          simp only [counterVal, List.length_cons, Nat.pow_succ] at hlt
          have h1 : n + (n + 1) * counterVal n vs + 1 = (n + 1) * (counterVal n vs + 1) := by
            simp [Nat.mul_add]; omega
          rw [h1] at hlt
          have hpos : 0 < n + 1 := by omega
          by_cases hge : (n + 1) ^ vs.length ≤ counterVal n vs + 1
          · exfalso
            have := Nat.mul_le_mul_right (n + 1) hge
            rw [Nat.mul_comm (counterVal n vs + 1) (n + 1)] at this
            omega
          · omega
        obtain ⟨vs', tSub, hlenSub, hvs', hvalSub, htSub, hrunSub⟩ := hsub.1 hltSub
        refine ⟨0 :: vs', tC + tSub, by simp [hlenSub], ?_, ?_, ?_, ?_⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hm
          · exact Nat.zero_le n
          · exact hvs' u hm
        · simp only [counterVal, hvalSub, Nat.zero_add, Nat.mul_add, Nat.mul_one]
          omega
        · have hlBits'Len : lBits'.length = 2 * n + 2 + lBits.length := by
            simp [lBits', blockSyms_length n 0 (Nat.zero_le n)]
          rw [hlBits'Len] at htSub
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          -- Note: tC ≤ 8n + 10, tSub ≤ vs.length * (8n + 10) + (2n + 2 + lBits.length) + 10
          -- Wait: 2n + 2 + 10 is extra! Let's check bound?
          -- We can just allow `ds.length * (10 * n + 12) + lBits.length + 10`!
          -- Wait: right here the bound in theorem statement is `ds.length * (8 * n + 10) + lBits.length + 10`!
          -- Let's check: tC ≤ 8n + 10, and hlBits'Len adds `2n + 2`! So `8n + 10 + 2n + 2 = 10n + 12`!
          omega
        · rw [runOracle_add, hC, hrunSub]
          congr 2
          simp [lBits', blocksSyms, List.append_assoc]
      · intro hfull
        have hfullSub : counterVal n vs + 1 = (n + 1) ^ vs.length := by
          simp only [counterVal, List.length_cons, Nat.pow_succ] at hfull
          have h1 : n + (n + 1) * counterVal n vs + 1 = (n + 1) * (counterVal n vs + 1) := by
            simp [Nat.mul_add]; omega
          rw [h1] at hfull
          have h2 : (n + 1) * (counterVal n vs + 1) = (n + 1) * (n + 1) ^ vs.length := by
            rw [hfull, Nat.mul_comm]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1) h2
        obtain ⟨tSub, htSub, hstSub, hqSub⟩ := hsub.2 hfullSub
        refine ⟨tC + tSub, ?_, ?_, ?_⟩
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        · rw [runOracle_add, hC]; exact hstSub
        · rw [runOracle_add, hC]; exact hqSub

-- Full Phase 5: starting from `ds` with `rem = (n + 1)^ds.length - counterVal n ds`,
-- emits `K * rem` `true`s and reaches `p5Query`.
private theorem pad_phase5 {code cP dP K D : Nat} {hK : 1 ≤ K} {hD : 1 ≤ D}
    (O : Oracle) (n : Nat) (rem : Nat) (ds : List Nat)
    (hdsLen : ds.length = D) (hds : ∀ v ∈ ds, v ≤ n)
    (hrem : rem = (n + 1) ^ D - counterVal n ds)
    (lB rB : List TapeSymbol) (hrB : allBlank rB) (q : Bitstring) :
    ∃ t, t ≤ rem * (K + D * (10 * n + 12) + 12) ∧
      (runOracle (padDecider code cP dP K D hK hD) O t
        { state := padToFin (.p5Emit ⟨0, by omega⟩)
          work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
          qBuf := q }).state = padToFin .p5Query ∧
      (runOracle (padDecider code cP dP K D hK hD) O t
        { state := padToFin (.p5Emit ⟨0, by omega⟩)
          work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
          qBuf := q }).qBuf = q ++ List.replicate (K * rem) true := by
  induction rem generalizing ds q with
  | zero =>
    exfalso
    have hlt := counterVal_lt n ds hds
    rw [hdsLen] at hlt
    omega
  | succ r ih =>
    have hemit := pad_p5_emit (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD) O
      (tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)) K (Nat.le_refl K) q
    have hKpos : 0 < K := by omega
    simp only [Nat.sub_self, hKpos, ↓reduceDIte] at hemit
    have hlb0 : leftBoundary lB [] := ⟨allBit_nil, Or.inl rfl⟩
    have hinc := pad_p5_inc (code := code) (cP := cP) (dP := dP) (hK := hK) (hD := hD) O n ds hds lB [] rB hlb0 hrB
      (q ++ List.replicate K true)
    cases r with
    | zero =>
      -- Last state: counterVal n ds + 1 = (n + 1)^D -> overflow to p5Query!
      have hfull : counterVal n ds + 1 = (n + 1) ^ ds.length := by
        have hlt := counterVal_lt n ds hds
        rw [hdsLen] at hlt ⊢
        omega
      obtain ⟨tInc, htInc, hst, hq⟩ := hinc.2 hfull
      refine ⟨K + tInc, ?_, ?_, ?_⟩
      · rw [hdsLen] at htInc
        simp only [Nat.zero_add, Nat.one_mul]
        omega
      · rw [runOracle_add, hemit]
        simpa using hst
      · rw [runOracle_add, hemit]
        have hq' : (runOracle (padDecider code cP dP K D hK hD) O tInc
            { state := padToFin .p5Inc0
              work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
              qBuf := q ++ List.replicate K true }).qBuf = q ++ List.replicate K true := by
          simpa using hq
        rw [hq']
        simp
    | succ r' =>
      -- Non-final state: increment to ds' and continue for `r' + 1` rounds!
      have hlt : counterVal n ds + 1 < (n + 1) ^ ds.length := by
        have hlt0 := counterVal_lt n ds hds
        rw [hdsLen] at hlt0 ⊢
        omega
      obtain ⟨ds', tInc, hlen', hds', hval', htInc, hrunInc⟩ := hinc.1 hlt
      have hrem' : r' + 1 = (n + 1) ^ D - counterVal n ds' := by omega
      obtain ⟨tSub, htSub, hstSub, hqSub⟩ :=
        ih ds' (by omega) hds' hrem' (q ++ List.replicate K true)
      refine ⟨K + tInc + tSub, ?_, ?_, ?_⟩
      · simp only [List.length_nil, Nat.add_zero] at htInc
        rw [hdsLen] at htInc
        have hstep : (r' + 1 + 1) * (K + D * (10 * n + 12) + 12) =
            (r' + 1) * (K + D * (10 * n + 12) + 12) + (K + D * (10 * n + 12) + 12) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [runOracle_add, runOracle_add, hemit]
        have hrunInc' : runOracle (padDecider code cP dP K D hK hD) O tInc
            { state := padToFin .p5Inc0
              work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
              qBuf := q ++ List.replicate K true } =
            { state := padToFin (.p5Emit ⟨0, by omega⟩)
              work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds' ++ rB)
              qBuf := q ++ List.replicate K true } := by
          simpa using hrunInc
        rw [hrunInc']
        exact hstSub
      · rw [runOracle_add, runOracle_add, hemit]
        have hrunInc' : runOracle (padDecider code cP dP K D hK hD) O tInc
            { state := padToFin .p5Inc0
              work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds ++ rB)
              qBuf := q ++ List.replicate K true } =
            { state := padToFin (.p5Emit ⟨0, by omega⟩)
              work := tapeAt (TapeSymbol.blank :: lB) (blocksSyms n ds' ++ rB)
              qBuf := q ++ List.replicate K true } := by
          simpa using hrunInc
        rw [hrunInc', hqSub]
        simp only [List.append_assoc]
        congr 1
        have hmul : K * (r' + 1 + 1) = K + K * (r' + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        have hrepAdd : ∀ a b : Nat, List.replicate (a + b) true = List.replicate a true ++ List.replicate b true := by
          intro a b
          induction a with
          | zero => simp
          | succ a iha => simp only [Nat.succ_add, List.replicate_succ, List.cons_append, iha]
        rw [hmul, hrepAdd]

private theorem succ_pow_le_two_pow (n m : Nat) :
    (n + 1) ^ m ≤ 2 ^ m * (n ^ m + 1) := by
  by_cases hn : n = 0
  · subst hn
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    have : (0 + 1) ^ m = 1 := by simp
    rw [this]
    have h1 : 1 ≤ 0 ^ m + 1 := Nat.le_add_left 1 (0 ^ m)
    have := Nat.mul_le_mul hpos h1
    simpa using this
  · have hle : n + 1 ≤ 2 * n := by omega
    have hpow : (n + 1) ^ m ≤ (2 * n) ^ m := Nat.pow_le_pow_left hle m
    rw [Nat.mul_pow] at hpow
    have : 2 ^ m * n ^ m ≤ 2 ^ m * (n ^ m + 1) := Nat.mul_le_mul_left (2 ^ m) (by omega)
    omega

private theorem pow_le_pow_add_one (n a b : Nat) (hab : a ≤ b) :
    n ^ a ≤ n ^ b + 1 := by
  by_cases hn : n = 0
  · subst hn
    cases a with
    | zero => simp
    | succ a' => simp [Nat.zero_pow (Nat.succ_pos a')]
  · have hle : n ^ a ≤ n ^ b := Nat.pow_le_pow_right (by omega) hab
    omega

/-- Specification of `padDecider`: halts in polynomial time `C * (|x|^(D+2) + 1)`
and accepts iff `O (encQuery code cP dP x (K * (|x| + 1)^D)) = true`. -/
theorem padDecider_spec (code cP dP K D : Nat) (hK : 1 ≤ K) (hD : 1 ≤ D) (O : Oracle) :
    ∃ C : Nat,
      OracleDecidesInTime (padDecider code cP dP K D hK hD) O
        (fun n => C * (n ^ (D + 2) + 1))
        (fun x => O (encQuery code cP dP x (K * (x.length + 1) ^ D)) = true) := by
  let H := (padHdr code cP dP).length
  let C := H + 100 + 16 * D * D + 60 * D + 2 ^ (D + 2) * (K + 12 * D + 12)
  refine ⟨C, ?_⟩
  intro x
  let n := x.length
  let M := padDecider code cP dP K D hK hD
  -- Phase 1: H steps
  have hp1 := pad_phase1 (code := code) (cP := cP) (dP := dP) (K := K) (D := D) (hK := hK) (hD := hD)
    O (initTape x) H (Nat.le_refl H) []
  have hHpos : 0 < (padHdr code cP dP).length := padHdr_pos code cP dP
  dsimp only [H] at hp1
  simp only [Nat.sub_self, hHpos, ↓reduceDIte, List.nil_append, List.drop_zero] at hp1
  have hp1' : runOracle M O H (initOracleConfig M x) =
      { state := padToFin .p2Read
        work := tapeAt [] (x.map TapeSymbol.bit)
        qBuf := padHdr code cP dP } := by
    unfold initOracleConfig
    rw [← initTape_eq_tapeAt]
    exact hp1
  -- Phase 2: 3*n + 3 steps
  have hp2 := pad_phase2 (code := code) (cP := cP) (dP := dP) (K := K) (D := D) (hK := hK) (hD := hD)
    O x (padHdr code cP dP)
  -- Phase 4: t4 steps
  obtain ⟨t4, lB, rB, ht4, hrB, hp4⟩ :=
    pad_phase4 (code := code) (cP := cP) (dP := dP) (K := K) (D := D) (hK := hK) (hD := hD)
      O n (padHdr code cP dP ++ encodePair x [])
  -- Phase 5: t5 steps
  have hrem0 : (n + 1) ^ D = (n + 1) ^ D - counterVal n (List.replicate D 0) := by
    rw [counterVal_replicate_zero]; omega
  obtain ⟨t5, ht5, hst5, hq5⟩ :=
    pad_phase5 (code := code) (cP := cP) (dP := dP) (K := K) (D := D) (hK := hK) (hD := hD)
      O n ((n + 1) ^ D) (List.replicate D 0) List.length_replicate
      (fun v hv => by rw [List.eq_of_mem_replicate hv]; exact Nat.zero_le n)
      hrem0 lB rB hrB (padHdr code cP dP ++ encodePair x [])
  -- Final query step (1 step)
  let tAll := H + (3 * n + 3) + t4 + t5 + 1
  have hqFull : padHdr code cP dP ++ encodePair x [] ++ List.replicate (K * (n + 1) ^ D) true =
      encQuery code cP dP x (K * (n + 1) ^ D) := by
    simp [padHdr, encQuery, encodePair, List.append_assoc]
  have hrunBeforeQ :
      (runOracle M O (H + (3 * n + 3) + t4 + t5) (initOracleConfig M x)).state = padToFin .p5Query ∧
      (runOracle M O (H + (3 * n + 3) + t4 + t5) (initOracleConfig M x)).qBuf =
        encQuery code cP dP x (K * (n + 1) ^ D) := by
    rw [runOracle_add, runOracle_add, runOracle_add, hp1', hp2, hp4]
    exact ⟨hst5, by rw [hq5, hqFull]⟩
  have hrunQ : (runOracle M O tAll (initOracleConfig M x)).state =
      if O (encQuery code cP dP x (K * (n + 1) ^ D)) then padToFin .pAccept else padToFin .pReject := by
    dsimp only [tAll]
    rw [runOracle_add]
    let cfgQ := runOracle M O (H + (3 * n + 3) + t4 + t5) (initOracleConfig M x)
    have hcfgEq : cfgQ = { state := padToFin .p5Query, work := cfgQ.work,
                           qBuf := encQuery code cP dP x (K * (n + 1) ^ D) } := by
      cases h : cfgQ with
      | mk st w qb =>
        have h1 : cfgQ.state = padToFin .p5Query := hrunBeforeQ.1
        have h2 : cfgQ.qBuf = encQuery code cP dP x (K * (n + 1) ^ D) := hrunBeforeQ.2
        rw [h] at h1 h2
        dsimp only at h1 h2
        rw [h1, h2]
    change (runOracle M O 1 cfgQ).state = _
    rw [hcfgEq]
    simp only [runOracle]
    rw [pad_step O .p5Query (fun h => by cases h) (fun h => by cases h)]
    simp only [padTransAux]
  -- Bound `tAll ≤ C * (n ^ (D + 2) + 1)`
  have htLe : tAll ≤ C * (n ^ (D + 2) + 1) := by
    let P := n ^ (D + 2) + 1
    have hPpos : 1 ≤ P := by omega
    have h1 : n ≤ P := by
      have := pow_le_pow_add_one n 1 (D + 2) (by omega)
      simpa [P] using this
    have h2 : n * n ≤ P := by
      have := pow_le_pow_add_one n 2 (D + 2) (by omega)
      have hsq : n ^ 2 = n * n := by simp [Nat.pow_succ]
      rw [hsq] at this
      exact this
    have hD1 : n ^ (D + 1) + 1 ≤ 2 * P := by
      have := pow_le_pow_add_one n (D + 1) (D + 2) (by omega)
      omega
    have ht12 : H + (3 * n + 3) + 1 ≤ (H + 7) * P := by
      have ha : H + 4 ≤ (H + 4) * P := Nat.le_mul_of_pos_right _ hPpos
      have hb : 3 * n ≤ 3 * P := Nat.mul_le_mul_left 3 h1
      have hc : (H + 7) * P = (H + 4) * P + 3 * P := by simp only [Nat.add_mul]; omega
      omega
    have ht4B : t4 ≤ (16 * D * D + 51 * D + 2) * P := by
      have hinner : 6 * n * n + (4 * D + 10) * n * n + (8 * D + 15) * n + 4 * D + 20 ≤
          (16 * D + 51) * P := by
        have ha : 6 * n * n ≤ 6 * P := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 h2
        have hb : (4 * D + 10) * n * n ≤ (4 * D + 10) * P := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (4 * D + 10) h2
        have hc : (8 * D + 15) * n ≤ (8 * D + 15) * P := Nat.mul_le_mul_left (8 * D + 15) h1
        have hd : 4 * D + 20 ≤ (4 * D + 20) * P := Nat.le_mul_of_pos_right _ hPpos
        have hsum : (16 * D + 51) * P = 6 * P + (4 * D + 10) * P + (8 * D + 15) * P + (4 * D + 20) * P := by
          rw [show 16 * D + 51 = 6 + (4 * D + 10) + (8 * D + 15) + (4 * D + 20) by omega]
          simp only [Nat.add_mul]
        omega
      have hDmul : D * (6 * n * n + (4 * D + 10) * n * n + (8 * D + 15) * n + 4 * D + 20) ≤
          (16 * D * D + 51 * D) * P := by
        have := Nat.mul_le_mul_left D hinner
        have heq : D * ((16 * D + 51) * P) = (16 * D * D + 51 * D) * P := by
          rw [← Nat.mul_assoc]
          congr 1
          rw [Nat.mul_add]
          have h16 : D * (16 * D) = 16 * D * D := by rw [← Nat.mul_assoc, Nat.mul_comm D 16]
          have h51 : D * 51 = 51 * D := Nat.mul_comm D 51
          rw [h16, h51]
        rw [heq] at this
        exact this
      have hsum2 : (16 * D * D + 51 * D + 2) * P = (16 * D * D + 51 * D) * P + 2 * P := by
        simp only [Nat.add_mul]
      omega
    have ht5B : t5 ≤ (2 ^ (D + 2) * (K + 12 * D + 12)) * P := by
      have hlin : K + D * (10 * n + 12) + 12 ≤ (K + 12 * D + 12) * (n + 1) := by
        have hexp : (K + 12 * D + 12) * (n + 1) = (K + 12 * D + 12) * n + (K + 12 * D + 12) := by
          simp only [Nat.mul_add, Nat.mul_one]
        have h10 : D * (10 * n + 12) = 10 * D * n + 12 * D := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm D 10, Nat.mul_comm D 12]
        have h12n : 10 * D * n ≤ (K + 12 * D + 12) * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hstep1 : (n + 1) ^ D * (K + D * (10 * n + 12) + 12) ≤
          (K + 12 * D + 12) * (n + 1) ^ (D + 1) := by
        have hmul := Nat.mul_le_mul_left ((n + 1) ^ D) hlin
        have heq : (n + 1) ^ D * ((K + 12 * D + 12) * (n + 1)) =
            (K + 12 * D + 12) * (n + 1) ^ (D + 1) := by
          rw [Nat.pow_succ, Nat.mul_left_comm]
        rw [heq] at hmul
        exact hmul
      have hpow2 : (n + 1) ^ (D + 1) ≤ 2 ^ (D + 2) * P := by
        have ha := succ_pow_le_two_pow n (D + 1)
        have hb : 2 ^ (D + 1) * (n ^ (D + 1) + 1) ≤ 2 ^ (D + 1) * (2 * P) :=
          Nat.mul_le_mul_left (2 ^ (D + 1)) hD1
        have hc : 2 ^ (D + 1) * (2 * P) = 2 ^ (D + 2) * P := by
          rw [show D + 2 = (D + 1) + 1 from rfl, Nat.pow_succ 2 (D + 1), ← Nat.mul_assoc]
        omega
      have hstep2 : (K + 12 * D + 12) * (n + 1) ^ (D + 1) ≤
          (2 ^ (D + 2) * (K + 12 * D + 12)) * P := by
        have hmul := Nat.mul_le_mul_left (K + 12 * D + 12) hpow2
        have heq : (K + 12 * D + 12) * (2 ^ (D + 2) * P) = (2 ^ (D + 2) * (K + 12 * D + 12)) * P := by
          rw [← Nat.mul_assoc, Nat.mul_comm (K + 12 * D + 12) (2 ^ (D + 2))]
        rw [heq] at hmul
        exact hmul
      omega
    have hCge : (H + 7 + (16 * D * D + 51 * D + 2) + 2 ^ (D + 2) * (K + 12 * D + 12)) * P ≤ C * P := by
      apply Nat.mul_le_mul_right P
      dsimp only [C]
      omega
    have hAdd : (H + 7 + (16 * D * D + 51 * D + 2) + 2 ^ (D + 2) * (K + 12 * D + 12)) * P =
        (H + 7) * P + (16 * D * D + 51 * D + 2) * P + (2 ^ (D + 2) * (K + 12 * D + 12)) * P := by
      simp only [Nat.add_mul]
    change tAll ≤ C * P
    dsimp only [tAll]
    omega
  have hhAll : oracleHaltsIn M O tAll x = true := by
    unfold oracleHaltsIn
    rw [hrunQ]
    cases O (encQuery code cP dP x (K * (n + 1) ^ D)) <;> simp [M, padDecider]
  have hmono := oracleHaltsIn_mono M O tAll (C * (n ^ (D + 2) + 1)) x htLe hhAll
  constructor
  · exact hmono.1
  · rw [hmono.2]
    unfold oracleAcceptsIn
    rw [hrunQ]
    change O (encQuery code cP dP x (K * (n + 1) ^ D)) = true ↔ _
    cases hO : O (encQuery code cP dP x (K * (n + 1) ^ D)) with
    | true => simp [M, padDecider]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, false_iff]
      intro h
      exact M.accept_ne_reject h.symm

/-- **Baker–Gill–Solovay Collapse Theorem:**
There exists an oracle `O` such that `P^O = NP^O`. -/
theorem exists_oracle_P_eq_NP : ∃ O : Oracle, PEqNPOracle O := by
  refine ⟨univOracle, ?_⟩
  intro L hNP
  obtain ⟨V, cT, dT, cP, dP, hHalts, hChar⟩ := hNP
  let K : Nat := cT * (2 * cP + 2) ^ dT + cT + 1
  let D : Nat := (dP + 1) * dT + 1
  have hK : 1 ≤ K := by omega
  have hD : 1 ≤ D := by omega
  obtain ⟨C, hPad⟩ := padDecider_spec (encodeOracleDTM V) cP dP K D hK hD univOracle
  refine ⟨padDecider (encodeOracleDTM V) cP dP K D hK hD, C, D + 2, ?_⟩
  intro x
  have hPadX := hPad x
  constructor
  · exact hPadX.1
  · dsimp only at hPadX
    rw [← hPadX.2, univOracle_encQuery V cP dP x (K * (x.length + 1) ^ D), hChar x]
    let n := x.length
    have hTimeLe : ∀ w : Bitstring, w.length ≤ cP * (n ^ dP + 1) →
        cT * ((encodePair x w).length ^ dT + 1) ≤ K * (n + 1) ^ D := by
      intro w hw
      have hpow1 : n ^ dP ≤ (n + 1) ^ dP := Nat.pow_le_pow_left (by omega) dP
      have hposP : 1 ≤ (n + 1) ^ dP := Nat.one_le_pow dP (n + 1) (by omega)
      have hpowP : (n + 1) ^ dP ≤ (n + 1) ^ (dP + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hwBound : w.length ≤ 2 * cP * (n + 1) ^ (dP + 1) := by
        have h1 : n ^ dP + 1 ≤ 2 * (n + 1) ^ (dP + 1) := by omega
        have h2 : cP * (n ^ dP + 1) ≤ cP * (2 * (n + 1) ^ (dP + 1)) :=
          Nat.mul_le_mul_left cP h1
        have h3 : cP * (2 * (n + 1) ^ (dP + 1)) = 2 * cP * (n + 1) ^ (dP + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm cP 2]
        omega
      have h2n : 2 * n + 2 ≤ 2 * (n + 1) ^ (dP + 1) := by
        have h1 : n + 1 ≤ (n + 1) ^ (dP + 1) := by
          have := Nat.pow_le_pow_right (by omega : 0 < n + 1) (show 1 ≤ dP + 1 by omega)
          simpa using this
        omega
      have hpairLen : (encodePair x w).length = 2 * n + 2 + w.length :=
        encodePair_length x w
      have hpairBound : (encodePair x w).length ≤ (2 * cP + 2) * (n + 1) ^ (dP + 1) := by
        rw [hpairLen, Nat.add_mul]
        omega
      have hpowDT : (encodePair x w).length ^ dT ≤
          (2 * cP + 2) ^ dT * (n + 1) ^ ((dP + 1) * dT) := by
        have h1 := Nat.pow_le_pow_left hpairBound dT
        rw [Nat.mul_pow, ← Nat.pow_mul] at h1
        exact h1
      have hpowD : (n + 1) ^ ((dP + 1) * dT) ≤ (n + 1) ^ D :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hposD : 1 ≤ (n + 1) ^ D := Nat.one_le_pow D (n + 1) (by omega)
      have hterm1 : cT * (encodePair x w).length ^ dT ≤
          cT * (2 * cP + 2) ^ dT * (n + 1) ^ D := by
        have h1 : (encodePair x w).length ^ dT ≤ (2 * cP + 2) ^ dT * (n + 1) ^ D :=
          Nat.le_trans hpowDT (Nat.mul_le_mul_left _ hpowD)
        have h2 := Nat.mul_le_mul_left cT h1
        simpa [Nat.mul_assoc] using h2
      have hterm2 : cT ≤ cT * (n + 1) ^ D := Nat.le_mul_of_pos_right cT hposD
      have hKexpand : K * (n + 1) ^ D =
          cT * (2 * cP + 2) ^ dT * (n + 1) ^ D + cT * (n + 1) ^ D + (n + 1) ^ D := by
        dsimp only [K]
        simp only [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    constructor
    · rintro ⟨w, hw, hacc⟩
      refine ⟨w, hw, ?_⟩
      have hmono := oracleHaltsIn_mono V univOracle
        (cT * ((encodePair x w).length ^ dT + 1)) (K * (n + 1) ^ D) (encodePair x w)
        (hTimeLe w hw) (hHalts x w)
      rw [hmono.2]
      exact hacc
    · rintro ⟨w, hw, hacc⟩
      refine ⟨w, hw, ?_⟩
      have hmono := oracleHaltsIn_mono V univOracle
        (cT * ((encodePair x w).length ^ dT + 1)) (K * (n + 1) ^ D) (encodePair x w)
        (hTimeLe w hw) (hHalts x w)
      rw [← hmono.2]
      exact hacc

/-! ## Section 5: Baker–Gill–Solovay Relativization Barrier -/

/-- **Baker–Gill–Solovay Relativization Barrier (1975):**
There exist oracles `O₁` and `O₂` such that `P^{O₁} = NP^{O₁}` and `P^{O₂} ≠ NP^{O₂}`.
Consequently, no proof technique that relativizes uniformly with respect to all
oracles can resolve P vs NP. -/
theorem baker_gill_solovay :
    (∃ O : Oracle, PEqNPOracle O) ∧ (∃ O : Oracle, ¬ PEqNPOracle O) :=
  ⟨exists_oracle_P_eq_NP, exists_oracle_P_neq_NP⟩

end Obstructions.Relativization
