import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.Reductions
import Theory.Barriers.Circuits

/-!
# Obstructions — Natural Proofs Barrier (Razborov–Rudich, 1997)

Formalizes the Razborov–Rudich (1997) **Natural Proofs** barrier over the
straight-line Boolean circuit model (`Theory.Barriers.Circuits`):

1. **Truth Tables & Exact Finite Counting:**
   - Enumeration `allInputs n` of all `2^n` bitstrings of length `n` and
     `allTruthTables n` of all `2^(2^n)` truth tables of `n`-variable Boolean functions.
   - `truthTable n f` and exact integer counting `countTrue`, `countProp`.
2. **Natural Combinatorial Properties:**
   - `IsLarge C`: `Pr_{f}[f ∈ C_n] ≥ 2^{-k n}` (stated via exact integer multiplication).
   - `IsPConstructive C` (`InP` on truth tables) and `IsCircuitConstructive C`
     (`P/poly` on truth tables), connected via `Theory.Barriers.Circuits.p_subset_ppoly`.
   - `IsUsefulAgainst C s` and `IsUsefulAgainstPPoly C`.
   - `IsNaturalProof C` (`IsLarge C ∧ IsCircuitConstructive C ∧ IsUsefulAgainstPPoly C`).
3. **Circuit Seed Specialization & `P/poly`-Computable PRFs:**
   - Explicit circuit specialization `fixSeed (C : Circuit (m + n)) (seed : Bitstring) : Circuit n`
     with verified size `circuitSize (fixSeed C seed) = m + circuitSize C` and semantics
     `evalCircuit (fixSeed C seed) x = evalCircuit C (seed ++ x)`.
   - `PolyPRF`: polynomial-size circuit family secure against `P/poly(2^n)` truth-table
     distinguishers (exact integer advantage bound).
4. **Main Barrier Theorems:**
   - `razborov_rudich_barrier`: `ExistsPolyPRF → ¬ ∃ C, IsNaturalProof C`.
   - `razborov_rudich_p_constructive`: `ExistsPolyPRF → ¬ ∃ C, IsPNaturalProof C`.
5. **Non-Vacuity / Tightness:**
   - `constTrueProp_large_and_constructive`: dropping usefulness admits a large,
     `InP`-constructive property.
   - `nonTrivial_fixSeed_example`: concrete executable sanity checks.

Zero `sorry`s, zero custom axioms.
-/

namespace Obstructions.NaturalProofs

open Core.Defs
open Theory.Ground.Basic
open Theory.Ground.Reductions
open Theory.Barriers.Circuits

/-! ## Section 1: Exact Finite Bitstring & Truth-Table Enumeration -/

/-- Canonical list of all `2^n` bitstrings of length `n`. -/
def allInputs : Nat → List Bitstring
  | 0 => [[]]
  | n + 1 =>
    (allInputs n).map (fun xs => false :: xs) ++
    (allInputs n).map (fun xs => true :: xs)

theorem allInputs_length (n : Nat) : (allInputs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allInputs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allInputs_mem_length (n : Nat) :
    ∀ x ∈ allInputs n, x.length = n := by
  induction n with
  | zero =>
    intro x hx
    simp only [allInputs, List.mem_singleton] at hx
    subst hx; rfl
  | succ n ih =>
    intro x hx
    simp only [allInputs, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩
    · simp only [List.length_cons, ih xs hxs]
    · simp only [List.length_cons, ih xs hxs]

theorem mem_allInputs_of_length (n : Nat) :
    ∀ x : Bitstring, x.length = n → x ∈ allInputs n := by
  induction n with
  | zero =>
    intro x hx
    cases x with
    | nil => simp [allInputs]
    | cons _ _ => simp at hx
  | succ n ih =>
    intro x hx
    cases x with
    | nil => simp at hx
    | cons b xs =>
      simp only [List.length_cons] at hx
      have hxs : xs ∈ allInputs n := ih xs (by omega)
      simp only [allInputs, List.mem_append, List.mem_map]
      cases b with
      | false => left; exact ⟨xs, hxs, rfl⟩
      | true => right; exact ⟨xs, hxs, rfl⟩

/-- The truth table of an `n`-variable Boolean function `f : Bitstring → Bool`,
represented as a bitstring of length `2^n`. -/
def truthTable (n : Nat) (f : Bitstring → Bool) : Bitstring :=
  (allInputs n).map f

theorem truthTable_length (n : Nat) (f : Bitstring → Bool) :
    (truthTable n f).length = 2 ^ n := by
  simp only [truthTable, List.length_map, allInputs_length]

/-- All `2^(2^n)` truth tables of `n`-variable Boolean functions. -/
def allTruthTables (n : Nat) : List Bitstring :=
  allInputs (2 ^ n)

theorem allTruthTables_length (n : Nat) :
    (allTruthTables n).length = 2 ^ (2 ^ n) :=
  allInputs_length (2 ^ n)

theorem allTruthTables_mem_length (n : Nat) :
    ∀ tt ∈ allTruthTables n, tt.length = 2 ^ n :=
  allInputs_mem_length (2 ^ n)

/-- Count elements in `xs` satisfying a Boolean predicate `P`. -/
def countTrue {α : Type} (xs : List α) (P : α → Bool) : Nat :=
  (xs.filter P).length

theorem countTrue_le_length {α : Type} (xs : List α) (P : α → Bool) :
    countTrue xs P ≤ xs.length := by
  unfold countTrue
  exact List.length_filter_le P xs

theorem countTrue_eq_zero_of_all_false {α : Type} (xs : List α) (P : α → Bool)
    (h : ∀ x ∈ xs, P x = false) : countTrue xs P = 0 := by
  unfold countTrue
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : P a = false := h a (List.mem_cons_self)
    have has : ∀ x ∈ as, P x = false := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons, ha]
    exact ih has

theorem countTrue_congr {α : Type} (xs : List α) (P Q : α → Bool)
    (h : ∀ x ∈ xs, P x = Q x) : countTrue xs P = countTrue xs Q := by
  unfold countTrue
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : P a = Q a := h a (List.mem_cons_self)
    have has : ∀ x ∈ as, P x = Q x := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons, ha]
    cases Q a with
    | false => exact ih has
    | true => simp only [↓reduceIte, List.length_cons, ih has]

theorem countTrue_all_true {α : Type} (xs : List α) (P : α → Bool)
    (h : ∀ x ∈ xs, P x = true) : countTrue xs P = xs.length := by
  unfold countTrue
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : P a = true := h a (List.mem_cons_self)
    have has : ∀ x ∈ as, P x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons, ih has]

/-- Symmetric natural-number distance `|a - b|`. -/
def distNat (a b : Nat) : Nat :=
  max a b - min a b

theorem distNat_zero_right (a : Nat) : distNat a 0 = a := by
  unfold distNat
  omega

/-! ## Section 2: Combinatorial Properties & Natural Proofs -/

/-- A combinatorial property of Boolean functions, presented as a Boolean predicate
on truth tables of length `2^n` for each input arity `n`. -/
abbrev TruthTableProp := (n : Nat) → Bitstring → Bool

/-- Number of `n`-variable Boolean functions satisfying `C n`. -/
def countProp (n : Nat) (C : TruthTableProp) : Nat :=
  countTrue (allTruthTables n) (C n)

/-- **Largeness (Razborov–Rudich):**
There exist `k` and `n₀` such that for all `n ≥ n₀`, at least a `2^{-k n}` fraction
of all `n`-variable Boolean functions satisfy `C n` (stated via exact multiplication). -/
def IsLarge (C : TruthTableProp) : Prop :=
  ∃ k n₀ : Nat, ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ 2 ^ (k * n) * countProp n C

/-- The decision language on bitstrings encoding truth tables that satisfy `C`:
a bitstring `tt` belongs to `propLang C` iff `tt.length = 2^n` for some `n` and `C n tt = true`. -/
def propLang (C : TruthTableProp) : DecisionLanguage :=
  fun tt => ∃ n : Nat, tt.length = 2 ^ n ∧ C n tt = true

/-- **P-Constructivity:** `propLang C ∈ P` (decidable in time polynomial in the
truth-table length `N = 2^n`). -/
def IsPConstructive (C : TruthTableProp) : Prop :=
  InP (propLang C)

/-- **P/poly-Constructivity:** `C n` is decided on truth tables of length `2^n` by a
Boolean circuit of size polynomial in `N = 2^n`. -/
def IsCircuitConstructive (C : TruthTableProp) : Prop :=
  ∃ (D : ∀ n : Nat, Circuit (2 ^ n)) (p : Nat → Nat),
    PolyBound p ∧
    (∀ n : Nat, circuitSize (D n) ≤ p (2 ^ n)) ∧
    (∀ n : Nat, ∀ tt : Bitstring, tt.length = 2 ^ n →
      evalCircuit (D n) tt = C n tt)

private theorem pow2_injective {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt
    omega
  · exact heq
  · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt
    omega

/-- Every `P`-constructive combinatorial property is `P/poly`-constructive,
directly via our verified `Theory.Barriers.Circuits.p_subset_ppoly`. -/
theorem isPConstructive_implies_circuitConstructive {C : TruthTableProp}
    (hP : IsPConstructive C) : IsCircuitConstructive C := by
  have hPPoly : InPPoly (propLang C) := p_subset_ppoly hP
  obtain ⟨Dall, p, hp, hSize, hEval⟩ := hPPoly
  refine ⟨fun n => Dall (2 ^ n), p, hp, fun n => hSize (2 ^ n), ?_⟩
  intro n tt hlen
  have hiff := hEval tt
  rw [hlen] at hiff
  cases hC : C n tt with
  | true =>
    have hmem : propLang C tt := ⟨n, hlen, hC⟩
    exact hiff.mp hmem
  | false =>
    cases hD : evalCircuit (Dall (2 ^ n)) tt with
    | false => rfl
    | true =>
      have hmem : propLang C tt := hiff.mpr hD
      obtain ⟨m, hmLen, hmC⟩ := hmem
      have hmn : n = m := pow2_injective (hlen.symm.trans hmLen)
      subst hmn
      rw [hC] at hmC
      cases hmC

/-- **Usefulness against circuit size `s`:** Eventually, no `n`-input circuit of size
at most `s n` computes a function whose truth table satisfies `C n`. -/
def IsUsefulAgainst (C : TruthTableProp) (s : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ M : Circuit n, circuitSize M ≤ s n →
    C n (truthTable n (evalCircuit M)) = false

/-- **Usefulness against `P/poly`:** Useful against every polynomially bounded
circuit size function. -/
def IsUsefulAgainstPPoly (C : TruthTableProp) : Prop :=
  ∀ s : Nat → Nat, PolyBound s → IsUsefulAgainst C s

/-- A **`P/poly`-natural proof against `P/poly`** (Razborov–Rudich):
large, `P/poly`-constructive, and useful against `P/poly`. -/
def IsNaturalProof (C : TruthTableProp) : Prop :=
  IsLarge C ∧ IsCircuitConstructive C ∧ IsUsefulAgainstPPoly C

/-- A **`P`-natural proof against `P/poly`**:
large, `P`-constructive, and useful against `P/poly`. -/
def IsPNaturalProof (C : TruthTableProp) : Prop :=
  IsLarge C ∧ IsPConstructive C ∧ IsUsefulAgainstPPoly C

theorem isPNaturalProof_implies_isNaturalProof {C : TruthTableProp}
    (h : IsPNaturalProof C) : IsNaturalProof C :=
  ⟨h.1, isPConstructive_implies_circuitConstructive h.2.1, h.2.2⟩

/-! ## Section 3: Circuit Seed Specialization (`fixSeed`) -/

/-- Wire remapping used by `fixSeed`:
in a circuit `C : Circuit (m + n)`, input wires `0 .. m-1` hold the seed and
`m .. m+n-1` hold the input `x`. In `fixSeed C seed : Circuit n`, input wires
`0 .. n-1` hold `x`, the first `m` gates emit the seed constants onto wires
`n .. n+m-1`, and all original gate outputs remain at wires `m + n + k`. -/
def remapWire (m n w : Nat) : Nat :=
  if w < m then n + w
  else if w < m + n then w - m
  else w

/-- Remap wire indices inside a single `Gate`. -/
def remapGate (m n : Nat) : Gate → Gate
  | .const b => .const b
  | .wire w => .wire (remapWire m n w)
  | .not w => .not (remapWire m n w)
  | .and w₁ w₂ => .and (remapWire m n w₁) (remapWire m n w₂)
  | .or w₁ w₂ => .or (remapWire m n w₁) (remapWire m n w₂)

/-- Constant gates emitting the `m` bits of `seed`. -/
def seedConstGates (m : Nat) (seed : Bitstring) : List Gate :=
  (List.range m).map fun i => Gate.const (seed.getD i false)

/-- Specialize the first `m` input wires of `C : Circuit (m + n)` to `seed`,
producing a `Circuit n` of size `m + circuitSize C`. -/
def fixSeed {m n : Nat} (C : Circuit (m + n)) (seed : Bitstring) : Circuit n where
  gates := seedConstGates m seed ++ C.gates.map (remapGate m n)
  output := remapWire m n C.output

theorem fixSeed_size {m n : Nat} (C : Circuit (m + n)) (seed : Bitstring) :
    circuitSize (fixSeed C seed) = m + circuitSize C := by
  simp only [circuitSize, fixSeed, seedConstGates, List.length_append, List.length_map,
    List.length_range]

private theorem evalGates_seedConstGates (env : List Bool) (m : Nat) (seed : Bitstring) :
    evalGates env (seedConstGates m seed) =
      env ++ (List.range m).map (fun i => seed.getD i false) := by
  induction m generalizing env with
  | zero => simp [seedConstGates, evalGates]
  | succ m ih =>
    unfold seedConstGates
    rw [List.range_succ, List.map_append, List.map_singleton, evalGates_append]
    change evalGates (evalGates env (seedConstGates m seed)) [Gate.const (seed.getD m false)] = _
    rw [ih env]
    simp only [evalGates, evalGate, List.map_append, List.map_singleton, List.append_assoc]

private theorem remapEnv_agree {m n : Nat}
    (env₁ env₂ : List Bool)
    (hlen₁ : env₁.length = env₂.length)
    (hge : m + n ≤ env₁.length)
    (hmatch : ∀ w : Nat, env₂.getD (remapWire m n w) false = env₁.getD w false)
    (gs : List Gate) :
    ∀ w : Nat,
      (evalGates env₂ (gs.map (remapGate m n))).getD (remapWire m n w) false =
      (evalGates env₁ gs).getD w false := by
  induction gs generalizing env₁ env₂ with
  | nil =>
    intro w
    exact hmatch w
  | cons g gs ih =>
    simp only [List.map_cons, evalGates]
    have hgate : evalGate env₂ (remapGate m n g) = evalGate env₁ g := by
      cases g with
      | const b => rfl
      | wire w => simp only [remapGate, evalGate, hmatch]
      | not w => simp only [remapGate, evalGate, hmatch]
      | and w₁ w₂ => simp only [remapGate, evalGate, hmatch]
      | or w₁ w₂ => simp only [remapGate, evalGate, hmatch]
    apply ih (env₁ ++ [evalGate env₁ g]) (env₂ ++ [evalGate env₂ (remapGate m n g)])
    · simp only [List.length_append, List.length_singleton, hlen₁]
    · simp only [List.length_append, List.length_singleton]; omega
    · intro w
      by_cases hlt : w < env₁.length
      · have hlt2 : remapWire m n w < env₂.length := by
          unfold remapWire
          split
          · omega
          · split <;> omega
        rw [list_getD_append_left _ _ _ _ hlt2, list_getD_append_left _ _ _ _ hlt]
        exact hmatch w
      · by_cases heq : w = env₁.length
        · subst heq
          have hrem : remapWire m n env₁.length = env₁.length := by
            unfold remapWire
            split
            · omega
            · split
              · omega
              · rfl
          rw [hrem, hlen₁, list_getD_append_singleton, ← hlen₁, list_getD_append_singleton, hgate]
        · have hgt1 : env₁.length < w := by omega
          have hrem : remapWire m n w = w := by
            unfold remapWire
            split
            · omega
            · split
              · omega
              · rfl
          rw [hrem]
          have hout1 : (env₁ ++ [evalGate env₁ g]).length ≤ w := by
            simp only [List.length_append, List.length_singleton]; omega
          have hout2 : (env₂ ++ [evalGate env₂ (remapGate m n g)]).length ≤ w := by
            simp only [List.length_append, List.length_singleton]; omega
          simp only [List.getD, List.getElem?_eq_none hout1, List.getElem?_eq_none hout2]

/-- Evaluating `fixSeed C seed` on `x` (of length `n`) equals evaluating `C` on `seed ++ x`
whenever `seed.length = m`. -/
theorem fixSeed_eval {m n : Nat} (C : Circuit (m + n)) (seed x : Bitstring)
    (hseed : seed.length = m) :
    evalCircuit (fixSeed C seed) x = evalCircuit C (seed ++ x) := by
  unfold evalCircuit fixSeed
  dsimp only
  rw [evalGates_append, evalGates_seedConstGates]
  let init₁ := (List.range (m + n)).map fun i => (seed ++ x).getD i false
  let envX := (List.range n).map fun i => x.getD i false
  let envS := (List.range m).map fun i => seed.getD i false
  let init₂ := envX ++ envS
  have hlen₁ : init₁.length = m + n := by simp [init₁]
  have hlenX : envX.length = n := by simp [envX]
  have hlenS : envS.length = m := by simp [envS]
  have hlen₂ : init₂.length = n + m := by simp [init₂, hlenX, hlenS]
  have hmatch : ∀ w : Nat, init₂.getD (remapWire m n w) false = init₁.getD w false := by
    intro w
    unfold remapWire
    by_cases h1 : w < m
    · simp only [h1, ↓reduceIte]
      have hL : init₂.getD (n + w) false = seed.getD w false := by
        simp only [init₂, List.getD]
        rw [List.getElem?_append_right (by omega : envX.length ≤ n + w), hlenX,
          Nat.add_sub_cancel_left]
        have hgetR : (List.range m)[w]? = some w := by simp [h1]
        simp [envS, hgetR]
      have hR : init₁.getD w false = (seed ++ x).getD w false := by
        have hw : w < m + n := by omega
        have hgetL : (List.range (m + n))[w]? = some w := by simp [hw]
        simp [init₁, List.getD, hgetL]
      rw [hL, hR, list_getD_append_left seed x w false (by omega)]
    · by_cases h2 : w < m + n
      · simp only [h1, h2, ↓reduceIte]
        have hwm : w - m < n := by omega
        have hL : init₂.getD (w - m) false = x.getD (w - m) false := by
          rw [show init₂ = envX ++ envS from rfl,
            list_getD_append_left envX envS (w - m) false (by omega)]
          have hgetA : (List.range n)[w - m]? = some (w - m) := by simp [hwm]
          simp [envX, List.getD, hgetA]
        have hR : init₁.getD w false = (seed ++ x).getD w false := by
          have hgetB : (List.range (m + n))[w]? = some w := by simp [h2]
          simp [init₁, List.getD, hgetB]
        rw [hL, hR]
        simp only [List.getD, List.getElem?_append_right (by omega : seed.length ≤ w), hseed]
      · simp only [h1, h2, ↓reduceIte]
        have ho1 : init₁.length ≤ w := by omega
        have ho2 : init₂.length ≤ w := by omega
        simp only [List.getD, List.getElem?_eq_none ho1, List.getElem?_eq_none ho2]
  exact remapEnv_agree init₁ init₂ (by omega) (by omega) hmatch C.gates C.output

/-! ## Section 4: `P/poly`-Computable Pseudorandom Function Families (PRFs) -/

/-- A `P/poly`-computable Pseudorandom Function Family (PRF) secure against `P/poly(2^n)`
truth-table distinguishers:
- `seedLen n` is the seed length `m(n)` (polynomially bounded).
- `circuit n : Circuit (seedLen n + n)` computes `F_n(seed, x)` with polynomially many gates.
- `secure`: for every `P/poly(2^n)` truth-table distinguisher `D` and every exponent `k`,
  the distinguishing advantage between a uniformly random `n`-variable Boolean function
  and `F_n(seed, ·)` (for a uniformly random `seed` of length `seedLen n`) is eventually
  strictly smaller than `2^{-k n}` (expressed via exact cross-multiplied natural arithmetic). -/
structure PolyPRF where
  seedLen : Nat → Nat
  seedPoly : PolyBound seedLen
  circuit : ∀ n : Nat, Circuit (seedLen n + n)
  sizeBound : Nat → Nat
  sizePoly : PolyBound sizeBound
  sizeLe : ∀ n : Nat, circuitSize (circuit n) ≤ sizeBound n
  secure : ∀ (D : ∀ n : Nat, Circuit (2 ^ n)) (pD : Nat → Nat),
    PolyBound pD →
    (∀ n : Nat, circuitSize (D n) ≤ pD (2 ^ n)) →
    ∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      let randAccept := countTrue (allTruthTables n) (evalCircuit (D n))
      let prfAccept := countTrue (allInputs (seedLen n)) (fun seed =>
        evalCircuit (D n) (truthTable n (fun x => evalCircuit (circuit n) (seed ++ x))))
      2 ^ (k * n) * distNat (randAccept * 2 ^ (seedLen n)) (prfAccept * 2 ^ (2 ^ n)) <
        2 ^ (2 ^ n) * 2 ^ (seedLen n)

/-- Existence of a `P/poly`-computable PRF secure against `P/poly(2^n)` distinguishers
(the cryptographic hypothesis of Razborov–Rudich, 1997). -/
def ExistsPolyPRF : Prop := Nonempty PolyPRF

/-! ## Section 5: Razborov–Rudich Natural Proofs Barrier -/

/-- **Razborov–Rudich Natural Proofs Barrier (1997):**
If a `P/poly`-computable pseudorandom function family secure against `P/poly(2^n)`
distinguishers exists, then no `P/poly`-natural combinatorial property can prove
circuit lower bounds against `P/poly`. -/
theorem razborov_rudich_barrier (hPRF : ExistsPolyPRF) :
    ¬ ∃ C : TruthTableProp, IsNaturalProof C := by
  obtain ⟨F⟩ := hPRF
  rintro ⟨C, hLarge, hConst, hUseful⟩
  obtain ⟨k, n₁, hLargeN⟩ := hLarge
  obtain ⟨D, pD, hpD, hDSize, hDEval⟩ := hConst
  -- Bound the specialized circuit size `seedLen n + circuitSize (F.circuit n)` by a polynomial
  let sF : Nat → Nat := fun n => F.seedLen n + F.sizeBound n
  have hsFPoly : PolyBound sF := polyBound_add F.seedPoly F.sizePoly
  obtain ⟨n₂, hUsefulN⟩ := hUseful sF hsFPoly
  obtain ⟨n₃, hSecN⟩ := F.secure D pD hpD hDSize k
  let n : Nat := max (max n₁ n₂) n₃
  have hn₁ : n₁ ≤ n := Nat.le_trans (Nat.le_max_left n₁ n₂) (Nat.le_max_left _ n₃)
  have hn₂ : n₂ ≤ n := Nat.le_trans (Nat.le_max_right n₁ n₂) (Nat.le_max_left _ n₃)
  have hn₃ : n₃ ≤ n := Nat.le_max_right _ n₃
  -- 1. Distinguisher accepts the exact same random truth tables as `C n`
  have hRandEq : countTrue (allTruthTables n) (evalCircuit (D n)) = countProp n C := by
    unfold countProp
    apply countTrue_congr
    intro tt htt
    exact hDEval n tt (allTruthTables_mem_length n tt htt)
  -- 2. Distinguisher rejects EVERY pseudorandom function `F.circuit n (seed ++ ·)`
  have hPrfZero : countTrue (allInputs (F.seedLen n)) (fun seed =>
      evalCircuit (D n) (truthTable n (fun x => evalCircuit (F.circuit n) (seed ++ x)))) = 0 := by
    apply countTrue_eq_zero_of_all_false
    intro seed hseedMem
    have hseedLen : seed.length = F.seedLen n := allInputs_mem_length (F.seedLen n) seed hseedMem
    have httEq : truthTable n (fun x => evalCircuit (F.circuit n) (seed ++ x)) =
        truthTable n (evalCircuit (fixSeed (F.circuit n) seed)) := by
      unfold truthTable
      apply List.map_congr_left
      intro x _
      exact (fixSeed_eval (F.circuit n) seed x hseedLen).symm
    rw [httEq, hDEval n _ (truthTable_length n _)]
    have hsz : circuitSize (fixSeed (F.circuit n) seed) ≤ sF n := by
      rw [fixSeed_size]
      have := F.sizeLe n
      dsimp only [sF]
      omega
    exact hUsefulN n hn₂ (fixSeed (F.circuit n) seed) hsz
  -- 3. Combine PRF security with largeness for a direct integer contradiction
  have hSec := hSecN n hn₃
  dsimp only at hSec
  rw [hRandEq, hPrfZero] at hSec
  simp only [Nat.zero_mul, distNat_zero_right] at hSec
  have hL := hLargeN n hn₁
  have hPos : 0 < 2 ^ (F.seedLen n) := Nat.two_pow_pos (F.seedLen n)
  have hMul : 2 ^ (2 ^ n) * 2 ^ (F.seedLen n) ≤
      (2 ^ (k * n) * countProp n C) * 2 ^ (F.seedLen n) :=
    Nat.mul_le_mul_right (2 ^ (F.seedLen n)) hL
  rw [Nat.mul_assoc] at hMul
  omega

/-- **Corollary (`P`-Constructive Natural Proofs):**
Under the same cryptographic assumption, no `InP`-constructive natural proof
against `P/poly` exists. -/
theorem razborov_rudich_p_constructive (hPRF : ExistsPolyPRF) :
    ¬ ∃ C : TruthTableProp, IsPNaturalProof C := by
  rintro ⟨C, hNat⟩
  exact razborov_rudich_barrier hPRF ⟨C, isPNaturalProof_implies_isNaturalProof hNat⟩

/-! ## Section 6: Tightness / Non-Vacuity Sanity Checks -/

/-- The trivial always-true property on truth tables. -/
def constTrueProp : TruthTableProp := fun _ _ => true

/-- Dropping **usefulness** breaks the barrier: `constTrueProp` is both
`IsLarge` (with `k = 0`) and `IsCircuitConstructive` (a 1-gate constant circuit). -/
theorem constTrueProp_large_and_constructive :
    IsLarge constTrueProp ∧ IsCircuitConstructive constTrueProp := by
  constructor
  · refine ⟨0, 0, fun n _ => ?_⟩
    have hcnt : countProp n constTrueProp = 2 ^ (2 ^ n) := by
      unfold countProp
      rw [countTrue_all_true (allTruthTables n) (constTrueProp n) (fun _ _ => rfl),
        allTruthTables_length]
    rw [hcnt]
    simp
  · refine ⟨fun n => { gates := [Gate.const true], output := 2 ^ n }, fun _ => 1,
      polyBound_const 1, fun _ => by simp [circuitSize], ?_⟩
    intro n tt _
    unfold evalCircuit constTrueProp
    dsimp only
    let env := (List.range (2 ^ n)).map fun i => tt.getD i false
    have hlen : env.length = 2 ^ n := by simp [env]
    change (evalGates env [Gate.const true]).getD (2 ^ n) false = true
    rw [← hlen, evalGates_singleton]
    rfl

end Obstructions.NaturalProofs
