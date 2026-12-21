import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions
import Theory.Ground.SymDTM
import Obstructions.Relativization

/-!
# Frontier — Deterministic Time Hierarchy Theorem (Hartmanis–Stearns, 1965)

Formalization of deterministic exponential time (`InEXP`), `P ⊆ EXP`, closure
under complement, effective `DTM` encoding/decoding, unconditional
diagonalization against **P**, and the modular `P ⊊ EXP` separation theorem on
the exact single-tape `Core.Defs.DTM` model:

1. **Class `InEXP` & `P ⊆ EXP`:**
   - `ExpBound T := ∃ c d : Nat, ∀ n : Nat, T n ≤ 2 ^ (c * (n ^ d + 1))`
   - `InEXP L := ∃ (M : DTM) (T : Nat → Nat), ExpBound T ∧ DecidesInTime M T L`
   - `expBound_const`, `expBound_of_polyBound`, `expBound_add`, `expBound_mul`
   - `p_subset_exp : ∀ L : DecisionLanguage, InP L → InEXP L`
   - `symDTM_inEXP`: transfers `SymDTM` exponential-time deciders to `InEXP`.

2. **Closure Under Complement (`flipDTM`):**
   - `flipDTM M` swaps `M.accept` and `M.reject`, preserving exact halting time.
   - `inP_compl : InP L → InP (fun x => ¬ L x)`
   - `inEXP_compl : InEXP L → InEXP (fun x => ¬ L x)`

3. **Effective `DTM` Encoding, Decoding & Surjective Enumeration:**
   - `encodeDTM : DTM → Nat`, `decodeDTM : Nat → DTM`,
     `decodeDTM_encodeDTM : decodeDTM (encodeDTM M) = M`
   - `enumDTMTriple`, `enumDTMTriple_surj`
   - Prefix-free bitstring wrapper `encPrefixedDTM` / `decPrefixedDTM` using
     `encUnary` / `decUnary` / `encodePair` / `decPair`.

4. **Unconditional Diagonalization Against `InP`:**
   - `diagLang : DecisionLanguage`: on input `x` of length `n`, if `x` decodes
     as `encodePair (encUnary (encodeDTM M)) pad`, accepts iff `M` does NOT
     accept `x` within `2 ^ n` steps.
   - `diagLang_not_inP : ¬ InP diagLang` (100% unconditional, kernel-verified).

5. **Deterministic Time Hierarchy (`P ⊊ EXP`):**
   - `UniversalDTMSimulator`: clean specification of a single-tape universal
     `DTM` that simulates `M` on `x` for `2 ^ |x|` steps within `ExpBound` time
     and returns the inverted halting outcome.
   - `diagLang_inEXP_of_universal : UniversalDTMSimulator → InEXP diagLang`
   - `p_ssubset_exp_of_universal : UniversalDTMSimulator →
       (∀ L, InP L → InEXP L) ∧ ∃ L, InEXP L ∧ ¬ InP L`
   - `hartmanis_stearns_abstract`: general time-hierarchy separation for any
     pair of time bounds `(t, T)` where `t` is eventually dominated by `T` and
     `T` admits a halting universal diagonal simulator.

Note: `p_subset_exp`, `inP_compl`, `inEXP_compl`, `symDTM_inEXP`,
`decodeDTM_encodeDTM`, `enumDTMTriple_surj`, and `diagLang_not_inP` are all
completely unconditional. Only `diagLang_inEXP_of_universal` and
`p_ssubset_exp_of_universal` take the explicit single-tape universal `DTM`
simulator construction as a parameter (analogous to Milestone 5b's syntactic
`PolyComputable` DTM emitter).

Complete kernel-verified proofs, zero custom axioms, zero Mathlib imports.
-/

namespace Theory.Frontier.TimeHierarchy

open Core.Defs
open Theory.Ground.PSubsetNP
open Theory.Ground.SymDTM
open Obstructions.Relativization

/-! ## Section 1: Exponential Time Bounds, `InEXP`, and `P ⊆ EXP` -/

/-- A time bound is exponential (in the complexity class **EXP**) if it is
bounded by `2 ^ poly(n)`. -/
def ExpBound (T : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, T n ≤ 2 ^ (c * (n ^ d + 1))

/-- Complexity class **EXP** (`DTIME(2^poly(n))`) on the `Core.Defs.DTM` model. -/
def InEXP (L : DecisionLanguage) : Prop :=
  ∃ (M : DTM) (T : Nat → Nat), ExpBound T ∧ DecidesInTime M T L

/-- Monotonicity helper: `m < 2 ^ m` for all `m : Nat`. -/
theorem lt_two_pow (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- Monotonicity helper: `m ≤ 2 ^ m` for all `m : Nat`. -/
theorem le_two_pow (m : Nat) : m ≤ 2 ^ m :=
  Nat.le_of_lt (lt_two_pow m)

/-- Helper: `n ^ a ≤ n ^ b + 1` whenever `a ≤ b`. -/
private theorem pow_le_pow_add_one (n a b : Nat) (hab : a ≤ b) :
    n ^ a ≤ n ^ b + 1 := by
  by_cases hn : n = 0
  · subst hn
    cases a with
    | zero => simp
    | succ k => simp [Nat.zero_pow (Nat.succ_pos k)]
  · have h := Nat.pow_le_pow_right (by omega : 0 < n) hab
    omega

/-- Every constant function is exponentially bounded. -/
theorem expBound_const (k : Nat) : ExpBound (fun _ => k) := by
  refine ⟨k, 0, fun _ => ?_⟩
  simp only [Nat.pow_zero]
  have hk : k ≤ k * (1 + 1) := by omega
  exact Nat.le_trans hk (le_two_pow (k * (1 + 1)))

/-- Every polynomial bound is an exponential bound. -/
theorem expBound_of_polyBound {T : Nat → Nat} (hT : PolyBound T) : ExpBound T := by
  rcases hT with ⟨c, d, h⟩
  refine ⟨c, d, fun n => Nat.le_trans (h n) (le_two_pow (c * (n ^ d + 1)))⟩

/-- `ExpBound` is closed under pointwise addition. -/
theorem expBound_add {T₁ T₂ : Nat → Nat} (h₁ : ExpBound T₁) (h₂ : ExpBound T₂) :
    ExpBound (fun n => T₁ n + T₂ n) := by
  rcases h₁ with ⟨c₁, d₁, hb₁⟩
  rcases h₂ with ⟨c₂, d₂, hb₂⟩
  refine ⟨2 * (c₁ + c₂) + 1, max d₁ d₂, fun n => ?_⟩
  let D := max d₁ d₂
  let E := 2 * (c₁ + c₂) * (n ^ D + 1)
  have hp1 : n ^ d₁ + 1 ≤ 2 * (n ^ D + 1) := by
    have := pow_le_pow_add_one n d₁ D (Nat.le_max_left d₁ d₂)
    omega
  have hp2 : n ^ d₂ + 1 ≤ 2 * (n ^ D + 1) := by
    have := pow_le_pow_add_one n d₂ D (Nat.le_max_right d₁ d₂)
    omega
  have hE1 : c₁ * (n ^ d₁ + 1) ≤ E := by
    have h1 := Nat.mul_le_mul_left c₁ hp1
    have h2 : c₁ * (2 * (n ^ D + 1)) = 2 * c₁ * (n ^ D + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm c₁ 2]
    have h3 : 2 * c₁ * (n ^ D + 1) ≤ E :=
      Nat.mul_le_mul_right (n ^ D + 1) (by omega)
    omega
  have hE2 : c₂ * (n ^ d₂ + 1) ≤ E := by
    have h1 := Nat.mul_le_mul_left c₂ hp2
    have h2 : c₂ * (2 * (n ^ D + 1)) = 2 * c₂ * (n ^ D + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm c₂ 2]
    have h3 : 2 * c₂ * (n ^ D + 1) ≤ E :=
      Nat.mul_le_mul_right (n ^ D + 1) (by omega)
    omega
  have hB1 : T₁ n ≤ 2 ^ E := Nat.le_trans (hb₁ n) (Nat.pow_le_pow_right (by decide) hE1)
  have hB2 : T₂ n ≤ 2 ^ E := Nat.le_trans (hb₂ n) (Nat.pow_le_pow_right (by decide) hE2)
  have hSum : T₁ n + T₂ n ≤ 2 ^ (E + 1) := by
    rw [Nat.pow_succ]
    omega
  have hExp : E + 1 ≤ (2 * (c₁ + c₂) + 1) * (n ^ D + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [E]
    omega
  exact Nat.le_trans hSum (Nat.pow_le_pow_right (by decide) hExp)

/-- `ExpBound` is closed under pointwise multiplication. -/
theorem expBound_mul {T₁ T₂ : Nat → Nat} (h₁ : ExpBound T₁) (h₂ : ExpBound T₂) :
    ExpBound (fun n => T₁ n * T₂ n) := by
  rcases h₁ with ⟨c₁, d₁, hb₁⟩
  rcases h₂ with ⟨c₂, d₂, hb₂⟩
  refine ⟨2 * (c₁ + c₂), max d₁ d₂, fun n => ?_⟩
  let D := max d₁ d₂
  have hp1 : n ^ d₁ + 1 ≤ 2 * (n ^ D + 1) := by
    have := pow_le_pow_add_one n d₁ D (Nat.le_max_left d₁ d₂)
    omega
  have hp2 : n ^ d₂ + 1 ≤ 2 * (n ^ D + 1) := by
    have := pow_le_pow_add_one n d₂ D (Nat.le_max_right d₁ d₂)
    omega
  have hE1 : c₁ * (n ^ d₁ + 1) ≤ 2 * c₁ * (n ^ D + 1) := by
    have h1 := Nat.mul_le_mul_left c₁ hp1
    rw [← Nat.mul_assoc, Nat.mul_comm c₁ 2] at h1
    exact h1
  have hE2 : c₂ * (n ^ d₂ + 1) ≤ 2 * c₂ * (n ^ D + 1) := by
    have h1 := Nat.mul_le_mul_left c₂ hp2
    rw [← Nat.mul_assoc, Nat.mul_comm c₂ 2] at h1
    exact h1
  have hProd : T₁ n * T₂ n ≤ 2 ^ (c₁ * (n ^ d₁ + 1) + c₂ * (n ^ d₂ + 1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (hb₁ n) (hb₂ n)
  have hExp : c₁ * (n ^ d₁ + 1) + c₂ * (n ^ d₂ + 1) ≤ 2 * (c₁ + c₂) * (n ^ D + 1) := by
    have hsum : 2 * c₁ * (n ^ D + 1) + 2 * c₂ * (n ^ D + 1) =
        2 * (c₁ + c₂) * (n ^ D + 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  exact Nat.le_trans hProd (Nat.pow_le_pow_right (by decide) hExp)

/-- **P ⊆ EXP**: every polynomial-time decidable language is decidable in
deterministic exponential time. -/
theorem p_subset_exp {L : DecisionLanguage} (hL : InP L) : InEXP L := by
  rcases hL with ⟨M, T, hPoly, hDec⟩
  exact ⟨M, T, expBound_of_polyBound hPoly, hDec⟩

/-- Any language decided by an 8-symbol `SymDTM` in exponential time belongs to
`InEXP` (via `compileSymDTM` from `Theory.Ground.SymDTM`). -/
theorem symDTM_inEXP {L : DecisionLanguage} (M : SymDTM) (T : Nat → Nat)
    (hExp : ExpBound T) (hDec : SymDecidesInTime M T L) : InEXP L := by
  let T' : Nat → Nat := fun n => 16 * (n ^ 2 + 1) + 7 * T n
  have hExp' : ExpBound T' :=
    expBound_add
      (expBound_of_polyBound ⟨16, 2, fun _ => Nat.le_refl _⟩)
      (expBound_mul (expBound_const 7) hExp)
  refine ⟨compileSymDTM M, T', hExp', ?_⟩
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
      have hA : (runSymDTM M (T x.length) (symInitConfig M x)).state = M.accept :=
        beq_iff_eq.mp h
      rw [hA]
      exact beq_iff_eq.mpr rfl
    · intro h
      change (sState M (runSymDTM M (T x.length) (symInitConfig M x)).state 0 ==
        sState M M.accept 0) = true at h
      exact beq_iff_eq.mpr (sState_inj M (beq_iff_eq.mp h))

/-! ## Section 2: Closure Under Complement (`flipDTM`) -/

/-- Swap the `accept` and `reject` states of a `DTM`, preserving its transition
function and halting time identically. -/
def flipDTM (M : DTM) : DTM where
  numStates := M.numStates
  start := M.start
  accept := M.reject
  reject := M.accept
  accept_ne_reject := M.accept_ne_reject.symm
  transition := M.transition

private def toFlipConfig (M : DTM) (cfg : Config M) : Config (flipDTM M) :=
  { state := cfg.state, tape := cfg.tape }

private theorem stepConfig_flipDTM (M : DTM) (cfg : Config M) :
    stepConfig (flipDTM M) (toFlipConfig M cfg) = toFlipConfig M (stepConfig M cfg) := by
  unfold stepConfig toFlipConfig
  have hcond : (cfg.state = M.reject ∨ cfg.state = M.accept) ↔
      (cfg.state = M.accept ∨ cfg.state = M.reject) := Or.comm
  by_cases h : cfg.state = M.accept ∨ cfg.state = M.reject
  · have h' : cfg.state = M.reject ∨ cfg.state = M.accept := hcond.mpr h
    simp only [flipDTM, h', h, ↓reduceIte]
  · have h' : ¬ (cfg.state = M.reject ∨ cfg.state = M.accept) := fun hc => h (hcond.mp hc)
    simp only [flipDTM, h', h, ↓reduceIte]

private theorem runDTM_flipDTM (M : DTM) (t : Nat) (cfg : Config M) :
    runDTM (flipDTM M) t (toFlipConfig M cfg) = toFlipConfig M (runDTM M t cfg) := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih =>
    simp only [runDTM]
    rw [stepConfig_flipDTM]
    exact ih (stepConfig M cfg)

theorem haltsIn_flipDTM (M : DTM) (t : Nat) (x : Bitstring) :
    haltsIn (flipDTM M) t x = haltsIn M t x := by
  unfold haltsIn
  have hinit : initConfig (flipDTM M) x = toFlipConfig M (initConfig M x) := rfl
  rw [hinit, runDTM_flipDTM]
  simp only [toFlipConfig, flipDTM]
  exact Bool.or_comm _ _

theorem acceptsIn_flipDTM_iff (M : DTM) (t : Nat) (x : Bitstring)
    (hh : haltsIn M t x = true) :
    acceptsIn (flipDTM M) t x = true ↔ acceptsIn M t x ≠ true := by
  unfold acceptsIn
  have hinit : initConfig (flipDTM M) x = toFlipConfig M (initConfig M x) := rfl
  rw [hinit, runDTM_flipDTM]
  change ((runDTM M t (initConfig M x)).state == M.reject) = true ↔
    ((runDTM M t (initConfig M x)).state == M.accept) ≠ true
  have hst : (runDTM M t (initConfig M x)).state = M.accept ∨
      (runDTM M t (initConfig M x)).state = M.reject := by
    unfold haltsIn at hh
    simpa [Bool.or_eq_true, beq_iff_eq] using hh
  rcases hst with hA | hR
  · rw [hA, beq_iff_eq, ne_eq, beq_iff_eq]
    constructor
    · intro h; exact absurd h M.accept_ne_reject
    · intro h; exact absurd rfl h
  · rw [hR, beq_iff_eq, ne_eq, beq_iff_eq]
    constructor
    · intro _ h; exact M.accept_ne_reject h.symm
    · intro _; rfl

/-- **P** is closed under complement. -/
theorem inP_compl {L : DecisionLanguage} (hL : InP L) : InP (fun x => ¬ L x) := by
  rcases hL with ⟨M, T, hPoly, hDec⟩
  refine ⟨flipDTM M, T, hPoly, fun x => ?_⟩
  have ⟨hh, hiff⟩ := hDec x
  constructor
  · rw [haltsIn_flipDTM]; exact hh
  · rw [acceptsIn_flipDTM_iff M (T x.length) x hh]
    exact not_congr hiff

/-- **EXP** is closed under complement. -/
theorem inEXP_compl {L : DecisionLanguage} (hL : InEXP L) : InEXP (fun x => ¬ L x) := by
  rcases hL with ⟨M, T, hExp, hDec⟩
  refine ⟨flipDTM M, T, hExp, fun x => ?_⟩
  have ⟨hh, hiff⟩ := hDec x
  constructor
  · rw [haltsIn_flipDTM]; exact hh
  · rw [acceptsIn_flipDTM_iff M (T x.length) x hh]
    exact not_congr hiff

/-- Monotonicity of halting for `Core.Defs.DTM`. -/
theorem haltsIn_mono (M : DTM) (t₁ t₂ : Nat) (x : Bitstring)
    (hle : t₁ ≤ t₂) (hh : haltsIn M t₁ x = true) :
    haltsIn M t₂ x = true ∧ acceptsIn M t₂ x = acceptsIn M t₁ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hst : (runDTM M t₁ (initConfig M x)).state = M.accept ∨
      (runDTM M t₁ (initConfig M x)).state = M.reject := by
    unfold haltsIn at hh
    simpa [Bool.or_eq_true, beq_iff_eq] using hh
  have heq : runDTM M (t₁ + k) (initConfig M x) = runDTM M t₁ (initConfig M x) := by
    rw [runDTM_add]
    exact runDTM_halted M k _ hst
  constructor
  · unfold haltsIn; rw [heq]; exact hh
  · unfold acceptsIn; rw [heq]

/-! ## Section 3: Effective `DTM` Encoding, Decoding & Surjective Enumeration -/

private def symToNat' : TapeSymbol → Nat
  | TapeSymbol.blank     => 0
  | TapeSymbol.bit false => 1
  | TapeSymbol.bit true  => 2

private def natToSym' : Nat → TapeSymbol
  | 0 => TapeSymbol.blank
  | 1 => TapeSymbol.bit false
  | _ => TapeSymbol.bit true

private theorem natToSym'_symToNat' (s : TapeSymbol) : natToSym' (symToNat' s) = s := by
  cases s with
  | blank => rfl
  | bit b => cases b <;> rfl

private def moveToNat' : Move → Nat
  | Move.left  => 0
  | Move.stay  => 1
  | Move.right => 2

private def natToMove' : Nat → Move
  | 0 => Move.left
  | 1 => Move.stay
  | _ => Move.right

private theorem natToMove'_moveToNat' (m : Move) : natToMove' (moveToNat' m) = m := by
  cases m <;> rfl

private def transEntryToNat {k : Nat} (e : Fin k × TapeSymbol × Move) : Nat :=
  pairNat e.1.val (pairNat (symToNat' e.2.1) (moveToNat' e.2.2))

private def natToTransEntry (k : Nat) (hk : 0 < k) (code : Nat) : Fin k × TapeSymbol × Move :=
  let (n1, r1) := unpairNat code
  let (w, d) := unpairNat r1
  (⟨n1 % k, Nat.mod_lt n1 hk⟩, natToSym' w, natToMove' d)

private theorem natToTransEntry_transEntryToNat {k : Nat} (hk : 0 < k)
    (e : Fin k × TapeSymbol × Move) :
    natToTransEntry k hk (transEntryToNat e) = e := by
  rcases e with ⟨ns, ws, mv⟩
  simp only [transEntryToNat, natToTransEntry, unpairNat_pairNat,
    Nat.mod_eq_of_lt ns.isLt, natToSym'_symToNat', natToMove'_moveToNat']

/-- Fallback 2-state rejecting `DTM` used when decoding malformed codes. -/
def defaultDTM : DTM := Theory.Ground.Basic.rejectAllDTM

/-- Effective encoding of any `Core.Defs.DTM` as a natural number. -/
def encodeDTM (M : DTM) : Nat :=
  let rows : List Nat :=
    (List.range M.numStates).flatMap fun i =>
      if hi : i < M.numStates then
        [ transEntryToNat (M.transition ⟨i, hi⟩ TapeSymbol.blank),
          transEntryToNat (M.transition ⟨i, hi⟩ (TapeSymbol.bit false)),
          transEntryToNat (M.transition ⟨i, hi⟩ (TapeSymbol.bit true)) ]
      else []
  pairNat M.numStates
    (pairNat M.start.val
      (pairNat M.accept.val
        (pairNat M.reject.val (encodeNatList rows))))

/-- Effective decoding of a natural number into a `Core.Defs.DTM`. -/
def decodeDTM (code : Nat) : DTM :=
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
        natToTransEntry k hk (table.getD (3 * s.val + symToNat' sym) 0) }
  else
    defaultDTM

private theorem flatMap_range_getD' {α : Type} (n : Nat) (f : Nat → List α)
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

/-- Exact round-trip property for `DTM` encoding and decoding. -/
theorem decodeDTM_encodeDTM (M : DTM) : decodeDTM (encodeDTM M) = M := by
  cases M with
  | mk numStates start accept reject accept_ne_reject transition =>
    unfold decodeDTM encodeDTM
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
          [ transEntryToNat (transition ⟨i, hi⟩ TapeSymbol.blank),
            transEntryToNat (transition ⟨i, hi⟩ (TapeSymbol.bit false)),
            transEntryToNat (transition ⟨i, hi⟩ (TapeSymbol.bit true)) ]
        else []
      have hlen : ∀ i < numStates, (f i).length = 3 := by
        intro i hi
        simp [f, hi]
      have hsym : symToNat' sym < 3 := by
        cases sym with
        | blank => decide
        | bit b => cases b <;> decide
      have hget := flatMap_range_getD' numStates f hlen 0 s.val (symToNat' sym) s.isLt hsym
      change natToTransEntry numStates _
        (((List.range numStates).flatMap f).getD (3 * s.val + symToNat' sym) 0) =
        transition s sym
      rw [hget]
      have hval : (f s.val).getD (symToNat' sym) 0 = transEntryToNat (transition s sym) := by
        simp only [f, s.isLt, ↓reduceDIte]
        cases sym with
        | blank => rfl
        | bit b => cases b <;> rfl
      rw [hval]
      exact natToTransEntry_transEntryToNat _ _
    · exact absurd hcond ‹_›

/-- Surjective enumeration of all triples `(M : DTM, c : Nat, d : Nat)`. -/
def enumDTMTriple (s : Nat) : DTM × Nat × Nat :=
  let (code, r) := unpairNat s
  let (c, d) := unpairNat r
  (decodeDTM code, c, d)

theorem enumDTMTriple_surj (M : DTM) (c d : Nat) :
    ∃ s : Nat, enumDTMTriple s = (M, c, d) := by
  refine ⟨pairNat (encodeDTM M) (pairNat c d), ?_⟩
  simp [enumDTMTriple, unpairNat_pairNat, decodeDTM_encodeDTM]

/-- Prefix-free bitstring encoding of a `DTM` together with arbitrary padding. -/
def encPrefixedDTM (M : DTM) (pad : Bitstring) : Bitstring :=
  encodePair (encUnary (encodeDTM M)) pad

/-- Decode `encodePair (encUnary code) pad` back to `decodeDTM code`. -/
def decPrefixedDTM (x : Bitstring) : Option DTM :=
  match decPair x with
  | none => none
  | some (hdr, _) =>
    match decUnary hdr with
    | some (code, []) => some (decodeDTM code)
    | _ => none

private theorem decUnary_encUnary_nil (k : Nat) :
    decUnary (encUnary k) = some (k, []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (match decUnary (encUnary k) with
      | none => none
      | some (m, rest) => some (m + 1, rest)) = some (k + 1, [])
    rw [ih]

private theorem decPair_encodePair_exact (x w : Bitstring) :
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

theorem decPrefixedDTM_encPrefixedDTM (M : DTM) (pad : Bitstring) :
    decPrefixedDTM (encPrefixedDTM M pad) = some M := by
  simp only [decPrefixedDTM, encPrefixedDTM, decPair_encodePair_exact, decUnary_encUnary_nil,
    decodeDTM_encodeDTM]

private theorem encPrefixedDTM_length (M : DTM) (pad : Bitstring) :
    (encPrefixedDTM M pad).length = (encPrefixedDTM M []).length + pad.length := by
  have hlen : ∀ a b : Bitstring, (encodePair a b).length = 2 * a.length + 2 + b.length := by
    intro a b
    induction a with
    | nil => simp [encodePair]; omega
    | cons x xs ih =>
      simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons, List.length_append] at ih ⊢
      omega
  unfold encPrefixedDTM
  rw [hlen, hlen]
  simp

/-! ## Section 4: Unconditional Diagonalization Against **P** -/

/-- Canonical diagonal language against all polynomial-time `DTM`s:
on input `x = encodePair (encUnary (encodeDTM M)) pad` of length `n`,
`x ∈ diagLang` iff `M` does NOT accept `x` within `2 ^ n` steps. -/
def diagLang : DecisionLanguage :=
  fun x =>
    match decPrefixedDTM x with
    | none => False
    | some M => acceptsIn M (2 ^ x.length) x ≠ true

/-- **Unconditional Separation from P:** `diagLang ∉ P`.
No polynomial-time `DTM` can decide `diagLang`. -/
theorem diagLang_not_inP : ¬ InP diagLang := by
  rintro ⟨M, T, ⟨c, d, hPoly⟩, hDec⟩
  let B := (encPrefixedDTM M []).length
  let n := freshLen B c d
  have hSpec := freshLen_spec B c d
  have hBn : B ≤ n := hSpec.1
  have hDom : c * (n ^ d + 1) < 2 ^ n := hSpec.2
  let pad := List.replicate (n - B) true
  let x := encPrefixedDTM M pad
  have hxLen : x.length = n := by
    dsimp only [x, pad]
    rw [encPrefixedDTM_length, List.length_replicate]
    dsimp only [B]
    omega
  have hTxLe : T x.length ≤ 2 ^ x.length := by
    rw [hxLen]
    have h1 := hPoly n
    omega
  have ⟨hh, hiff⟩ := hDec x
  have hAccEq : acceptsIn M (2 ^ x.length) x = acceptsIn M (T x.length) x :=
    (haltsIn_mono M (T x.length) (2 ^ x.length) x hTxLe hh).2
  have hDiag : diagLang x ↔ acceptsIn M (2 ^ x.length) x ≠ true := by
    unfold diagLang
    dsimp only [x]
    rw [decPrefixedDTM_encPrefixedDTM]
  rw [hDiag, hAccEq] at hiff
  by_cases hA : acceptsIn M (T x.length) x = true
  · exact hiff.mpr hA hA
  · exact hA (hiff.mp hA)

/-! ## Section 5: Deterministic Time Hierarchy (`P ⊊ EXP`) -/

/-- Specification of a single-tape universal `DTM` that decides `diagLang` in
exponential time by simulating any decoded `M` on `x` for `2 ^ |x|` steps and
inverting its accept/reject output. -/
structure UniversalDTMSimulator where
  machine : DTM
  timeBound : Nat → Nat
  time_exp : ExpBound timeBound
  decides : DecidesInTime machine timeBound diagLang

/-- If a universal `DTM` simulator for `diagLang` exists in `ExpBound` time,
then `diagLang ∈ EXP`. -/
theorem diagLang_inEXP_of_universal (U : UniversalDTMSimulator) : InEXP diagLang :=
  ⟨U.machine, U.timeBound, U.time_exp, U.decides⟩

/-- **Deterministic Time Hierarchy (`P ⊊ EXP`, conditional on `UniversalDTMSimulator`):**
`P ⊆ EXP`, and given a universal `ExpBound`-time `DTM` simulator for `diagLang`,
there exists a language `L ∈ EXP \ P`. -/
theorem p_ssubset_exp_of_universal (U : UniversalDTMSimulator) :
    (∀ L : DecisionLanguage, InP L → InEXP L) ∧
    ∃ L : DecisionLanguage, InEXP L ∧ ¬ InP L :=
  ⟨fun _ h => p_subset_exp h, ⟨diagLang, diagLang_inEXP_of_universal U, diagLang_not_inP⟩⟩

/-- **Abstract Hartmanis–Stearns Time Hierarchy Theorem:**
For any time-bound family `T` and target language `L` that flips every `M`
running in time `t(|x|)` whenever `t` is eventually dominated by `T` (on inputs
`encPrefixedDTM M pad` of sufficiently large length), if `L` is decidable in
time `T_U`, then `L` lies in `DTIME(T_U) \ DTIME(t)`. -/
theorem hartmanis_stearns_abstract
    (t : Nat → Nat) (T_sim : Nat → Nat)
    (hDom : ∀ M : DTM, ∃ pad : Bitstring,
      t (encPrefixedDTM M pad).length ≤ T_sim (encPrefixedDTM M pad).length)
    (U : DTM) (T_U : Nat → Nat)
    (hDecU : DecidesInTime U T_U (fun x =>
      match decPrefixedDTM x with
      | none => False
      | some M => acceptsIn M (T_sim x.length) x ≠ true)) :
    ∃ L : DecisionLanguage,
      DecidesInTime U T_U L ∧
      ¬ ∃ M : DTM, DecidesInTime M t L := by
  let L : DecisionLanguage := fun x =>
    match decPrefixedDTM x with
    | none => False
    | some M => acceptsIn M (T_sim x.length) x ≠ true
  refine ⟨L, hDecU, ?_⟩
  rintro ⟨M, hDecM⟩
  obtain ⟨pad, hle⟩ := hDom M
  let x := encPrefixedDTM M pad
  have ⟨hh, hiff⟩ := hDecM x
  have hAccEq : acceptsIn M (T_sim x.length) x = acceptsIn M (t x.length) x :=
    (haltsIn_mono M (t x.length) (T_sim x.length) x hle hh).2
  have hLx : L x ↔ acceptsIn M (T_sim x.length) x ≠ true := by
    dsimp only [L, x]
    rw [decPrefixedDTM_encPrefixedDTM]
  rw [hLx, hAccEq] at hiff
  by_cases hA : acceptsIn M (t x.length) x = true
  · exact hiff.mpr hA hA
  · exact hA (hiff.mp hA)

end Theory.Frontier.TimeHierarchy
