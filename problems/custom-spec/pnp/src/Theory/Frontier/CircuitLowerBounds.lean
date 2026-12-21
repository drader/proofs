import Core.Defs
import Theory.Ground.SAT
import Theory.Barriers.Circuits

/-!
# Frontier — Unconditional Circuit Lower Bounds

Phase 3 concrete lower-bound milestone in circuit complexity, built directly over
`Theory.Barriers.Circuits` (`Gate`, `Circuit`, `circuitSize`, `evalCircuit`) and
`Theory.Ground.SAT` (`Literal`, `Clause`, `CNF`, `evalCNF`):

1. **Shannon's Counting Lower Bound (`shannon_counting`, `shannon_exponential_lower_bound`):**
   - Exact circuit normalization (`clampWire`, `normGate`, `normGates`, `normCircuit`) mapping
     every `C : Circuit n` with `circuitSize C ≤ s` to an equivalent circuit in a finite
     computable enumeration `allNormCircuits n s` of size
     `(n + s + 1) * (2 + 2 * (n + s + 1) + 2 * (n + s + 1) ^ 2) ^ s`.
   - Proves via finite list pigeonhole (`exists_mem_not_mem_of_nodup_lt`) that for every `n ≥ 5`,
     there exists a Boolean function `f : Bitstring → Bool` requiring circuit size strictly
     greater than `2 ^ n / (4 * n)` (`shannon_exponential_lower_bound`).
2. **Explicit Exponential Depth-2 Lower Bounds for `PARITY_n`:**
   - Formalizes `parityBits`, `flipBit`, and DNF (`Term`, `DNF`, `evalTerm`, `evalDNF`).
   - Proves every DNF computing `PARITY_n` on `n`-bit inputs (`n ≥ 1`) has at least `2 ^ (n - 1)`
     terms (`parity_dnf_lower_bound`).
   - Proves by De Morgan duality (`dualDNF`) that every `CNF` computing `PARITY_n` on `n`-bit
     inputs (`n ≥ 1`) has at least `2 ^ (n - 1)` clauses (`parity_cnf_lower_bound`).

Pure core Lean 4 (no Mathlib imports), zero custom axioms.
-/

namespace Theory.Frontier.CircuitLowerBounds

open Core.Defs
open Theory.Ground.SAT
open Theory.Barriers.Circuits

/-! ## Section 1: Finite Bitstrings, Truth Tables, and List Pigeonhole -/

/-- All bitstrings of length `k`, in lexicographic-prefix order (`false :: ·` before `true :: ·`). -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

theorem allBoolLists_length : ∀ k : Nat, (allBoolLists k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [allBoolLists, List.length_append, List.length_map, allBoolLists_length k,
      Nat.pow_succ]
    omega

theorem mem_allBoolLists : ∀ {k : Nat} {xs : List Bool}, xs ∈ allBoolLists k ↔ xs.length = k
  | 0, xs => by
    cases xs <;> simp [allBoolLists]
  | k + 1, xs => by
    cases xs with
    | nil => simp [allBoolLists]
    | cons b bs =>
      cases b <;> simp [allBoolLists, mem_allBoolLists]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx.2 (fun u hu => hdisj u (List.mem_cons_of_mem a hu))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj a List.mem_cons_self h2

theorem allBoolLists_nodup : ∀ k : Nat, (allBoolLists k).Nodup
  | 0 => by simp [allBoolLists]
  | k + 1 => by
    unfold allBoolLists
    have ih := allBoolLists_nodup k
    apply nodup_append_of_disjoint
    · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro a ha hb
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨y, _, heq⟩
      cases heq

/-- Position of `x` inside `allBoolLists x.length`. -/
def bitstringIdx : List Bool → Nat
  | [] => 0
  | false :: bs => bitstringIdx bs
  | true :: bs => 2 ^ bs.length + bitstringIdx bs

theorem bitstringIdx_lt : ∀ x : List Bool, bitstringIdx x < 2 ^ x.length
  | [] => by simp [bitstringIdx]
  | false :: bs => by
    have ih := bitstringIdx_lt bs
    simp only [bitstringIdx, List.length_cons, Nat.pow_succ]
    omega
  | true :: bs => by
    have ih := bitstringIdx_lt bs
    simp only [bitstringIdx, List.length_cons, Nat.pow_succ]
    omega

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

private theorem getD_map_lt {α β : Type} (f : α → β) (xs : List α) (i : Nat) (da : α) (db : β)
    (hi : i < xs.length) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  simp [List.getD, hi]

theorem allBoolLists_getD_length :
    ∀ (n i : Nat), i < 2 ^ n → ((allBoolLists n).getD i []).length = n := by
  intro n i hi
  have hlen : i < (allBoolLists n).length := by rw [allBoolLists_length]; exact hi
  have hmem : (allBoolLists n).getD i [] ∈ allBoolLists n := by
    simp [List.getD, hlen]
  exact (mem_allBoolLists).mp hmem

theorem bitstringIdx_allBoolLists_getD :
    ∀ (n i : Nat), i < 2 ^ n → bitstringIdx ((allBoolLists n).getD i []) = i
  | 0, i, hi => by
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    rfl
  | n + 1, i, hi => by
    unfold allBoolLists
    have hlenL : ((allBoolLists n).map (false :: ·)).length = 2 ^ n := by
      rw [List.length_map, allBoolLists_length]
    by_cases hlt : i < 2 ^ n
    · have hltL : i < ((allBoolLists n).map (false :: ·)).length := by omega
      rw [list_getD_append_left _ _ i [] hltL]
      have hi' : i < (allBoolLists n).length := by rw [allBoolLists_length]; exact hlt
      rw [getD_map_lt (false :: ·) (allBoolLists n) i [] [] hi']
      simp only [bitstringIdx]
      exact bitstringIdx_allBoolLists_getD n i hlt
    · have hgeL : ((allBoolLists n).map (false :: ·)).length ≤ i := by omega
      rw [getD_append_right _ _ i [] hgeL, hlenL]
      have hsub : i - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      have hi' : i - 2 ^ n < (allBoolLists n).length := by rw [allBoolLists_length]; exact hsub
      rw [getD_map_lt (true :: ·) (allBoolLists n) (i - 2 ^ n) [] [] hi']
      simp only [bitstringIdx]
      rw [allBoolLists_getD_length n (i - 2 ^ n) hsub,
          bitstringIdx_allBoolLists_getD n (i - 2 ^ n) hsub]
      omega

private theorem filter_ne_length_lt {α : Type} [DecidableEq α] (xs : List α) (a : α) (h : a ∈ xs) :
    (xs.filter (fun x => decide (x ≠ a))).length < xs.length := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.length_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · have hdec : decide (a ≠ a) = false := by simp
      rw [List.filter_cons, hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := List.length_filter_le (fun y => decide (y ≠ a)) xs
      omega
    · have hlt := ih hmem
      by_cases heq : x = a
      · subst heq
        have hdec : decide (x ≠ x) = false := by simp
        rw [List.filter_cons, hdec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hdec : decide (x ≠ a) = true := decide_eq_true heq
        rw [List.filter_cons, hdec]
        simp only [↓reduceIte, List.length_cons]
        omega

/-- **Finite List Pigeonhole Principle:** If `A` has no duplicates and `B.length < A.length`,
then some element of `A` is missing from `B`. -/
theorem exists_mem_not_mem_of_nodup_lt {α : Type} [DecidableEq α]
    (A B : List α) (hnd : A.Nodup) (hlt : B.length < A.length) :
    ∃ a ∈ A, a ∉ B := by
  induction A generalizing B with
  | nil => simp at hlt
  | cons a as ih =>
    by_cases hmem : a ∈ B
    · rw [List.nodup_cons] at hnd
      let B' := B.filter (fun x => decide (x ≠ a))
      have hB'_lt : B'.length < B.length := filter_ne_length_lt B a hmem
      simp only [List.length_cons] at hlt
      obtain ⟨x, hx_as, hx_notB'⟩ := ih B' hnd.2 (by omega)
      refine ⟨x, List.mem_cons_of_mem a hx_as, ?_⟩
      intro hxB
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx_as)
      apply hx_notB'
      exact List.mem_filter.mpr ⟨hxB, decide_eq_true hne⟩
    · exact ⟨a, List.mem_cons_self, hmem⟩

/-! ## Section 2: Circuit Normalization & Shannon's Counting Lower Bound -/

/-- All normalized gates with wire references in `{0 .. W}`. -/
def allNormGates (W : Nat) : List Gate :=
  [.const false, .const true] ++
  (List.range (W + 1)).map Gate.wire ++
  (List.range (W + 1)).map Gate.not ++
  (List.range (W + 1)).flatMap (fun w₁ => (List.range (W + 1)).map (fun w₂ => Gate.and w₁ w₂)) ++
  (List.range (W + 1)).flatMap (fun w₁ => (List.range (W + 1)).map (fun w₂ => Gate.or w₁ w₂))

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.succ_mul]
    omega

theorem allNormGates_length (W : Nat) :
    (allNormGates W).length = 2 + 2 * (W + 1) + 2 * (W + 1) ^ 2 := by
  unfold allNormGates
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range]
  have hsq : ∀ (mk : Nat → Nat → Gate),
      ((List.range (W + 1)).flatMap (fun w₁ => (List.range (W + 1)).map (fun w₂ => mk w₁ w₂))).length =
      (W + 1) * (W + 1) := fun mk => by
    rw [length_flatMap_const _ _ (W + 1) (fun _ _ => by simp), List.length_range]
  rw [hsq Gate.and, hsq Gate.or, Nat.pow_two]
  omega

/-- All lists of length `s` drawn from `xs`. -/
def allListsOfLen {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | s + 1 => xs.flatMap fun a => (allListsOfLen xs s).map (a :: ·)

theorem allListsOfLen_length {α : Type} (xs : List α) :
    ∀ s : Nat, (allListsOfLen xs s).length = xs.length ^ s
  | 0 => rfl
  | s + 1 => by
    unfold allListsOfLen
    rw [length_flatMap_const _ _ (xs.length ^ s) (fun _ _ => by
      rw [List.length_map, allListsOfLen_length xs s])]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem mem_allListsOfLen {α : Type} {xs : List α} :
    ∀ {s : Nat} {ls : List α}, ls ∈ allListsOfLen xs s ↔ ls.length = s ∧ ∀ a ∈ ls, a ∈ xs
  | 0, ls => by
    cases ls <;> simp [allListsOfLen]
  | s + 1, ls => by
    cases ls with
    | nil =>
      simp only [allListsOfLen, List.mem_flatMap, List.mem_map, List.length_nil]
      constructor
      · rintro ⟨_, _, _, _, h⟩; cases h
      · rintro ⟨h, _⟩; omega
    | cons a as =>
      simp only [allListsOfLen, List.mem_flatMap, List.mem_map, List.length_cons]
      constructor
      · rintro ⟨a', ha', as', has', heq⟩
        cases heq
        have ih := (mem_allListsOfLen (s := s) (ls := as)).mp has'
        refine ⟨by omega, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha'
        · exact ih.2 b hb'
      · rintro ⟨hlen, hall⟩
        refine ⟨a, hall a List.mem_cons_self, as, ?_, rfl⟩
        exact (mem_allListsOfLen (s := s) (ls := as)).mpr
          ⟨by omega, fun b hb => hall b (List.mem_cons_of_mem a hb)⟩

/-- All normalized `n`-input circuits of size `s` (wire indices `≤ n + s`, output `≤ n + s`). -/
def allNormCircuits (n s : Nat) : List (Circuit n) :=
  let W := n + s
  (List.range (W + 1)).flatMap fun out =>
    (allListsOfLen (allNormGates W) s).map fun gs =>
      { gates := gs, output := out }

theorem allNormCircuits_length (n s : Nat) :
    (allNormCircuits n s).length =
      (n + s + 1) * (2 + 2 * (n + s + 1) + 2 * (n + s + 1) ^ 2) ^ s := by
  unfold allNormCircuits
  dsimp only
  rw [length_flatMap_const _ _ ((allNormGates (n + s)).length ^ s) (fun _ _ => by
    rw [List.length_map, allListsOfLen_length])]
  rw [List.length_range, allNormGates_length]

/-- Clamp wire index `w`: keep `w` if `w < limit`, else map to out-of-range sentinel `W`. -/
def clampWire (limit W w : Nat) : Nat :=
  if w < limit then w else W

private theorem clampWire_le (limit W w : Nat) (h : limit ≤ W) :
    clampWire limit W w ≤ W := by
  unfold clampWire
  split <;> omega

private theorem getD_clampWire (env : List Bool) (W w : Nat) (h : env.length ≤ W) :
    env.getD (clampWire env.length W w) false = env.getD w false := by
  unfold clampWire
  split
  · rfl
  · rename_i hge
    have h1 : env[W]? = none := List.getElem?_eq_none (by omega)
    have h2 : env[w]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD, h1, h2]

/-- Normalize a single gate evaluated at environment length `limit ≤ W`. -/
def normGate (limit W : Nat) : Gate → Gate
  | .const b => .const b
  | .wire w => .wire (clampWire limit W w)
  | .not w => .not (clampWire limit W w)
  | .and w₁ w₂ => .and (clampWire limit W w₁) (clampWire limit W w₂)
  | .or w₁ w₂ => .or (clampWire limit W w₁) (clampWire limit W w₂)

private theorem normGate_mem (limit W : Nat) (h : limit ≤ W) (g : Gate) :
    normGate limit W g ∈ allNormGates W := by
  unfold allNormGates
  cases g with
  | const b =>
    cases b <;> simp [normGate]
  | wire w =>
    have hlt : clampWire limit W w < W + 1 := Nat.lt_succ_of_le (clampWire_le limit W w h)
    simp [normGate, hlt]
  | not w =>
    have hlt : clampWire limit W w < W + 1 := Nat.lt_succ_of_le (clampWire_le limit W w h)
    simp [normGate, hlt]
  | and w₁ w₂ =>
    have h1 : clampWire limit W w₁ < W + 1 := Nat.lt_succ_of_le (clampWire_le limit W w₁ h)
    have h2 : clampWire limit W w₂ < W + 1 := Nat.lt_succ_of_le (clampWire_le limit W w₂ h)
    simp [normGate, h1, h2]
  | or w₁ w₂ =>
    have h1 : clampWire limit W w₁ < W + 1 := Nat.lt_succ_of_le (clampWire_le limit W w₁ h)
    have h2 : clampWire limit W w₂ < W + 1 := Nat.lt_succ_of_le (clampWire_le limit W w₂ h)
    simp [normGate, h1, h2]

private theorem evalGate_normGate (env : List Bool) (W : Nat) (h : env.length ≤ W) (g : Gate) :
    evalGate env (normGate env.length W g) = evalGate env g := by
  cases g <;> simp only [normGate, evalGate, getD_clampWire env W _ h]

/-- Normalize a gate list starting from environment length `limit`. -/
def normGates (limit W : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => normGate limit W g :: normGates (limit + 1) W gs

private theorem normGates_length (limit W : Nat) :
    ∀ gs : List Gate, (normGates limit W gs).length = gs.length
  | [] => rfl
  | _ :: gs => by simp [normGates, normGates_length (limit + 1) W gs]

private theorem normGates_mem (limit W : Nat) :
    ∀ (gs : List Gate), limit + gs.length ≤ W → ∀ g ∈ normGates limit W gs, g ∈ allNormGates W
  | [], _, _, hg => by cases hg
  | g :: gs, hle, g', hg' => by
    simp only [normGates, List.mem_cons] at hg'
    simp only [List.length_cons] at hle
    rcases hg' with rfl | hmem
    · exact normGate_mem limit W (by omega) g
    · exact normGates_mem (limit + 1) W gs (by omega) g' hmem

private theorem evalGates_normGates (W : Nat) :
    ∀ (gs : List Gate) (env : List Bool),
      env.length + gs.length ≤ W →
      evalGates env (normGates env.length W gs) = evalGates env gs
  | [], _, _ => rfl
  | g :: gs, env, hle => by
    simp only [normGates, evalGates]
    simp only [List.length_cons] at hle
    rw [evalGate_normGate env W (by omega) g]
    have hlen : (env ++ [evalGate env g]).length = env.length + 1 := by simp
    rw [← hlen]
    exact evalGates_normGates W gs (env ++ [evalGate env g]) (by omega)

/-- Normalize any `C : Circuit n` of size `≤ s` into an equivalent member of `allNormCircuits n s`. -/
def normCircuit (n s : Nat) (C : Circuit n) : Circuit n :=
  let W := n + s
  let gs := normGates n W C.gates ++ List.replicate (s - C.gates.length) (.const false)
  let out := if C.output < n + C.gates.length then C.output else W
  { gates := gs, output := out }

theorem normCircuit_mem (n s : Nat) (C : Circuit n) (hsz : circuitSize C ≤ s) :
    normCircuit n s C ∈ allNormCircuits n s := by
  unfold circuitSize at hsz
  unfold allNormCircuits normCircuit
  dsimp only
  rw [List.mem_flatMap]
  refine ⟨if C.output < n + C.gates.length then C.output else n + s, ?_, ?_⟩
  · rw [List.mem_range]
    split <;> omega
  · rw [List.mem_map]
    refine ⟨normGates n (n + s) C.gates ++ List.replicate (s - C.gates.length) (.const false), ?_, rfl⟩
    rw [mem_allListsOfLen]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, normGates_length, List.length_replicate]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact normGates_mem n (n + s) C.gates (by omega) g h1
      · have heq := List.eq_of_mem_replicate h2
        subst heq
        simp [allNormGates]

theorem evalCircuit_normCircuit (n s : Nat) (C : Circuit n) (hsz : circuitSize C ≤ s) (x : Bitstring) :
    evalCircuit (normCircuit n s C) x = evalCircuit C x := by
  unfold circuitSize at hsz
  unfold evalCircuit normCircuit
  dsimp only
  let initEnv := (List.range n).map fun i => x.getD i false
  have hinit : initEnv.length = n := by simp [initEnv]
  rw [evalGates_append]
  have hnorm : evalGates initEnv (normGates n (n + s) C.gates) = evalGates initEnv C.gates := by
    have h0 := evalGates_normGates (n + s) C.gates initEnv (by omega)
    rwa [hinit] at h0
  rw [hnorm]
  split
  · rename_i hlt
    have hlen : C.output < (evalGates initEnv C.gates).length := by
      rw [evalGates_length, hinit]; exact hlt
    exact evalGates_getD_lt _ _ C.output hlen
  · rename_i hge
    have hlen1 : (evalGates (evalGates initEnv C.gates)
        (List.replicate (s - C.gates.length) (.const false))).length = n + s := by
      rw [evalGates_length, evalGates_length, hinit, List.length_replicate]
      omega
    have hlen2 : (evalGates initEnv C.gates).length = n + C.gates.length := by
      rw [evalGates_length, hinit]
    have h1 : (evalGates (evalGates initEnv C.gates)
        (List.replicate (s - C.gates.length) (.const false)))[n + s]? = none :=
      List.getElem?_eq_none (by omega)
    have h2 : (evalGates initEnv C.gates)[C.output]? = none :=
      List.getElem?_eq_none (by omega)
    change (evalGates (evalGates initEnv C.gates)
        (List.replicate (s - C.gates.length) (.const false))).getD (n + s) false =
      (evalGates initEnv C.gates).getD C.output false
    rw [List.getD, List.getD, h1, h2]

/-- Truth table of `C : Circuit n` across `allBoolLists n` (length `2 ^ n`). -/
def circuitTT (n : Nat) (C : Circuit n) : List Bool :=
  (allBoolLists n).map (evalCircuit C)

/-- Boolean function induced by a truth table `tt` of length `2 ^ n`. -/
def fnOfTT (tt : List Bool) (x : Bitstring) : Bool :=
  tt.getD (bitstringIdx x) false

/-- **Shannon's Counting Lower Bound (Exact Form):**
Whenever `(n + s + 1) * (2 + 2*(n+s+1) + 2*(n+s+1)^2)^s < 2 ^ (2 ^ n)`, there exists a
Boolean function `f : Bitstring → Bool` that no `n`-input circuit of size `≤ s` computes. -/
theorem shannon_counting (n s : Nat)
    (hcount : (n + s + 1) * (2 + 2 * (n + s + 1) + 2 * (n + s + 1) ^ 2) ^ s < 2 ^ (2 ^ n)) :
    ∃ f : Bitstring → Bool, ∀ C : Circuit n, circuitSize C ≤ s →
      ∃ x : Bitstring, x.length = n ∧ evalCircuit C x ≠ f x := by
  let covered := (allNormCircuits n s).map (circuitTT n)
  have hcov_lt : covered.length < (allBoolLists (2 ^ n)).length := by
    rw [List.length_map, allNormCircuits_length, allBoolLists_length]
    exact hcount
  obtain ⟨tt, htt_mem, htt_not_cov⟩ :=
    exists_mem_not_mem_of_nodup_lt (allBoolLists (2 ^ n)) covered (allBoolLists_nodup (2 ^ n)) hcov_lt
  have htt_len : tt.length = 2 ^ n := (mem_allBoolLists).mp htt_mem
  refine ⟨fnOfTT tt, ?_⟩
  intro C hsz
  by_cases hdiff : ∃ x : Bitstring, x.length = n ∧ evalCircuit C x ≠ fnOfTT tt x
  · exact hdiff
  · exfalso
    have hagree : ∀ x : Bitstring, x.length = n → evalCircuit C x = fnOfTT tt x := by
      intro x hx
      by_cases heq : evalCircuit C x = fnOfTT tt x
      · exact heq
      · exfalso; exact hdiff ⟨x, hx, heq⟩
    have htt_eq : circuitTT n (normCircuit n s C) = tt := by
      apply List.ext_getElem
      · rw [circuitTT, List.length_map, allBoolLists_length, htt_len]
      · intro i h1 h2
        have hi : i < 2 ^ n := by rw [htt_len] at h2; exact h2
        have hlenA : i < (allBoolLists n).length := by rw [allBoolLists_length]; exact hi
        have hgetL : (circuitTT n (normCircuit n s C))[i]'h1 =
            evalCircuit (normCircuit n s C) ((allBoolLists n).getD i []) := by
          have hmap : (circuitTT n (normCircuit n s C))[i]'h1 =
              evalCircuit (normCircuit n s C) ((allBoolLists n)[i]'hlenA) :=
            List.getElem_map (f := evalCircuit (normCircuit n s C)) (l := allBoolLists n)
          rw [hmap]
          simp [List.getD, hlenA]
        rw [hgetL, evalCircuit_normCircuit n s C hsz,
            hagree _ (allBoolLists_getD_length n i hi),
            fnOfTT, bitstringIdx_allBoolLists_getD n i hi]
        simp [List.getD, h2]
    apply htt_not_cov
    exact List.mem_map.mpr ⟨normCircuit n s C, normCircuit_mem n s C hsz, htt_eq⟩

/-! ### Explicit Exponential Corollary (`2 ^ n / (4 * n)`) -/

private theorem four_mul_lt_pow_two : ∀ n : Nat, 5 ≤ n → 4 * n < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      rw [Nat.pow_succ]
      omega

private theorem gate_count_le_four_sq (k : Nat) (hk : 2 ≤ k) :
    2 + 2 * k + 2 * k ^ 2 ≤ 4 * k ^ 2 := by
  rw [Nat.pow_two]
  have h1 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have h2 : 2 ≤ k * k := by
    have : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  omega

private theorem pow_two_lt_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases heq : a = k
    · subst heq
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega : 0 < 2)
      rw [Nat.pow_succ]
      omega
    · have h1 := ih (by omega)
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
      rw [Nat.pow_succ]
      omega

/-- **Shannon's Exponential Circuit Lower Bound:**
For every `n ≥ 5`, there exists a Boolean function `f : Bitstring → Bool` whose minimum
Boolean circuit size strictly exceeds `2 ^ n / (4 * n)`. -/
theorem shannon_exponential_lower_bound (n : Nat) (hn : 5 ≤ n) :
    ∃ f : Bitstring → Bool, ∀ C : Circuit n,
      (∀ x : Bitstring, x.length = n → evalCircuit C x = f x) →
      2 ^ n / (4 * n) < circuitSize C := by
  let s := 2 ^ n / (4 * n)
  have h4n : 4 * n < 2 ^ n := four_mul_lt_pow_two n hn
  have h4ns : 4 * n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (4 * n)
  let k := n + s + 1
  have hk2 : 2 ≤ k := Nat.le_succ_of_le (Nat.le_trans (by omega : 2 ≤ n) (Nat.le_add_right n s))
  have hk_le : k ≤ 2 ^ n := by
    have hs_le : 20 * s ≤ 2 ^ n := by
      have : 20 * s ≤ 4 * n * s := Nat.mul_le_mul_right s (by omega)
      omega
    change n + s + 1 ≤ 2 ^ n
    omega
  have hgate : 2 + 2 * k + 2 * k ^ 2 ≤ 4 * k ^ 2 := gate_count_le_four_sq k hk2
  have hgate_pow : (2 + 2 * k + 2 * k ^ 2) ^ s ≤ (4 * k ^ 2) ^ s :=
    Nat.pow_le_pow_left hgate s
  have h4k2 : 4 * k ^ 2 ≤ 2 ^ (2 * n + 2) := by
    have hk2_le : k ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hk_le 2
    have hpow : 4 * (2 ^ n) ^ 2 = 2 ^ (2 * n + 2) := by
      rw [← Nat.pow_mul, Nat.mul_comm n 2]
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_add, Nat.add_comm 2 (2 * n)]
    have hmul : 4 * k ^ 2 ≤ 4 * (2 ^ n) ^ 2 := Nat.mul_le_mul_left 4 hk2_le
    omega
  have hpow_le : (4 * k ^ 2) ^ s ≤ 2 ^ ((2 * n + 2) * s) := by
    have h1 := Nat.pow_le_pow_left h4k2 s
    rwa [← Nat.pow_mul] at h1
  have hprod_le : k * (2 + 2 * k + 2 * k ^ 2) ^ s ≤ 2 ^ (n + (2 * n + 2) * s) := by
    have h1 : k * (2 + 2 * k + 2 * k ^ 2) ^ s ≤ 2 ^ n * 2 ^ ((2 * n + 2) * s) :=
      Nat.mul_le_mul hk_le (Nat.le_trans hgate_pow hpow_le)
    rwa [← Nat.pow_add] at h1
  have hexp_lt : n + (2 * n + 2) * s < 2 ^ n := by
    have h8s : 8 * s ≤ 4 * n * s := Nat.mul_le_mul_right s (by omega)
    have hmul4 : 4 * (n + (2 * n + 2) * s) = 4 * n + 2 * (4 * n * s) + 8 * s := by
      rw [Nat.mul_add, Nat.add_mul]
      have h1 : 4 * (2 * n * s) = 2 * (4 * n * s) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm 4 2]
      have h2 : 4 * (2 * s) = 8 * s := by
        rw [← Nat.mul_assoc]
      omega
    omega
  have hcount : k * (2 + 2 * k + 2 * k ^ 2) ^ s < 2 ^ (2 ^ n) :=
    Nat.lt_of_le_of_lt hprod_le (pow_two_lt_of_lt hexp_lt)
  obtain ⟨f, hf⟩ := shannon_counting n s hcount
  refine ⟨f, ?_⟩
  intro C hcomp
  by_cases hlt : s < circuitSize C
  · exact hlt
  · exfalso
    obtain ⟨x, hxlen, hneq⟩ := hf C (by omega)
    exact hneq (hcomp x hxlen)

/-! ## Section 3: Explicit Exponential Depth-2 (DNF & CNF) Lower Bounds for `PARITY_n` -/

/-- Exact parity (XOR) of all bits in a bitstring. -/
def parityBits : List Bool → Bool
  | [] => false
  | b :: bs => xor b (parityBits bs)

/-- Flip bit `i` of bitstring `x` (leaving `x` unchanged if `i ≥ x.length`). -/
def flipBit : List Bool → Nat → List Bool
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, i + 1 => b :: flipBit bs i

theorem flipBit_length : ∀ (x : List Bool) (i : Nat), (flipBit x i).length = x.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, i + 1 => by simp [flipBit, flipBit_length bs i]

theorem flipBit_getD_eq :
    ∀ (x : List Bool) (i : Nat), i < x.length → (flipBit x i).getD i false = !(x.getD i false)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: bs, i + 1, hi => by
    simp only [flipBit, List.getD_cons_succ]
    exact flipBit_getD_eq bs i (by simp at hi; omega)

theorem flipBit_getD_ne :
    ∀ (x : List Bool) (i j : Nat), j ≠ i → (flipBit x i).getD j false = x.getD j false
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: bs, i + 1, j + 1, hne => by
    simp only [flipBit, List.getD_cons_succ]
    exact flipBit_getD_ne bs i j (by omega)

theorem parityBits_flipBit :
    ∀ (x : List Bool) (i : Nat), i < x.length → parityBits (flipBit x i) = !(parityBits x)
  | [], _, hi => by simp at hi
  | b :: bs, 0, _ => by
    simp only [flipBit, parityBits]
    cases b <;> cases parityBits bs <;> rfl
  | b :: bs, i + 1, hi => by
    simp only [flipBit, parityBits]
    rw [parityBits_flipBit bs i (by simp at hi; omega)]
    cases b <;> cases parityBits bs <;> rfl

/-- Exact count of `n`-bit strings with `parityBits x = target` is `2 ^ (n - 1)` for `n ≥ 1`. -/
theorem parityBits_filter_length :
    ∀ (n : Nat), 1 ≤ n → ∀ (target : Bool),
      ((allBoolLists n).filter (fun x => parityBits x == target)).length = 2 ^ (n - 1)
  | 0, hn, _ => by omega
  | 1, _, target => by
    cases target <;> decide
  | n + 2, _, target => by
    unfold allBoolLists
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
    have hL : (allBoolLists (n + 1)).filter ((fun x => parityBits x == target) ∘ (false :: ·)) =
        (allBoolLists (n + 1)).filter (fun x => parityBits x == target) := by
      apply List.filter_congr
      intro x _
      simp [parityBits]
    have hR : (allBoolLists (n + 1)).filter ((fun x => parityBits x == target) ∘ (true :: ·)) =
        (allBoolLists (n + 1)).filter (fun x => parityBits x == !target) := by
      apply List.filter_congr
      intro x _
      simp only [Function.comp_apply, parityBits]
      cases parityBits x <;> cases target <;> rfl
    rw [hL, hR,
        parityBits_filter_length (n + 1) (by omega) target,
        parityBits_filter_length (n + 1) (by omega) (!target)]
    simp only [Nat.add_sub_cancel]
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, Nat.pow_succ]
    omega

/-- A DNF term is a conjunction of literals (`List Literal`). -/
abbrev Term := List Literal

/-- A Disjunctive Normal Form (depth-2 OR-of-ANDs) formula is a list of terms. -/
abbrev DNF := List Term

/-- Evaluate a conjunction term under `a`. -/
def evalTerm (t : Term) (a : Assignment) : Bool :=
  t.all fun l => evalLit l a

/-- Evaluate a DNF formula under `a`. -/
def evalDNF (d : DNF) (a : Assignment) : Bool :=
  d.any fun t => evalTerm t a

/-- Total assignment induced by a finite bitstring (padded with `false`). -/
def bitsAssign (x : Bitstring) : Assignment :=
  fun i => x.getD i false

private theorem evalTerm_eq_true_iff (t : Term) (a : Assignment) :
    evalTerm t a = true ↔ ∀ l ∈ t, evalLit l a = true := by
  unfold evalTerm
  exact List.all_eq_true

private theorem evalDNF_eq_true_iff (d : DNF) (a : Assignment) :
    evalDNF d a = true ↔ ∃ t ∈ d, evalTerm t a = true := by
  unfold evalDNF
  exact List.any_eq_true

private theorem nodup_length_le_of_unique_match {α β : Type} [DecidableEq β]
    (S : List α) (D : List β) (R : α → β → Prop)
    (hnd : S.Nodup)
    (hmatch : ∀ x ∈ S, ∃ t ∈ D, R x t)
    (huniq : ∀ t ∈ D, ∀ x₁ ∈ S, ∀ x₂ ∈ S, R x₁ t → R x₂ t → x₁ = x₂) :
    S.length ≤ D.length := by
  induction S generalizing D with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨t, htD, hRxt⟩ := hmatch x List.mem_cons_self
    let D' := D.filter (fun u => decide (u ≠ t))
    have hD'_lt : D'.length < D.length := filter_ne_length_lt D t htD
    have hxs_le : xs.length ≤ D'.length := by
      apply ih D' hnd.2
      · intro y hy
        obtain ⟨t', ht'D, hRyt'⟩ := hmatch y (List.mem_cons_of_mem x hy)
        have hne : t' ≠ t := by
          intro heq
          subst heq
          have hyx : y = x := huniq t' ht'D y (List.mem_cons_of_mem x hy) x List.mem_cons_self hRyt' hRxt
          exact hnd.1 (hyx ▸ hy)
        exact ⟨t', List.mem_filter.mpr ⟨ht'D, decide_eq_true hne⟩, hRyt'⟩
      · intro u hu x₁ hx₁ x₂ hx₂ h1 h2
        exact huniq u (List.mem_filter.mp hu).1 x₁ (List.mem_cons_of_mem x hx₁)
          x₂ (List.mem_cons_of_mem x hx₂) h1 h2
    simp only [List.length_cons]
    omega

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p hnd.2
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, nodup_filter p hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

/-- Core DNF lower bound for either `parityBits` (`target = true`) or its negation (`target = false`). -/
theorem parity_dnf_lower_bound_target (n : Nat) (hn : 1 ≤ n) (d : DNF) (target : Bool)
    (hcomp : ∀ x : Bitstring, x.length = n → evalDNF d (bitsAssign x) = (parityBits x == target)) :
    2 ^ (n - 1) ≤ d.length := by
  let S := (allBoolLists n).filter (fun x => parityBits x == target)
  have hS_len : S.length = 2 ^ (n - 1) := parityBits_filter_length n hn target
  have hS_nd : S.Nodup := nodup_filter _ (allBoolLists_nodup n)
  rw [← hS_len]
  apply nodup_length_le_of_unique_match S d (fun x t => evalTerm t (bitsAssign x) = true) hS_nd
  · intro x hx
    have hmem := List.mem_filter.mp hx
    have hxlen : x.length = n := (mem_allBoolLists).mp hmem.1
    have hev : evalDNF d (bitsAssign x) = true := by
      rw [hcomp x hxlen]
      exact hmem.2
    exact (evalDNF_eq_true_iff d (bitsAssign x)).mp hev
  · intro t ht x₁ hx₁ x₂ hx₂ hev₁ hev₂
    have hx₁len : x₁.length = n := (mem_allBoolLists).mp (List.mem_filter.mp hx₁).1
    have hx₂len : x₂.length = n := (mem_allBoolLists).mp (List.mem_filter.mp hx₂).1
    apply List.ext_getElem (hx₁len.trans hx₂len.symm)
    intro i h1 h2
    have hi : i < n := by omega
    -- First show term `t` must mention variable `i`; otherwise flipping bit `i` preserves `t` but flips parity
    have hmentions : ∃ l ∈ t, l.var = i := by
      by_cases hm : ∃ l ∈ t, l.var = i
      · exact hm
      · exfalso
        have hflip_term : evalTerm t (bitsAssign (flipBit x₁ i)) = true := by
          rw [evalTerm_eq_true_iff]
          intro l hl
          have hne : l.var ≠ i := fun h => hm ⟨l, hl, h⟩
          have hlit := (evalTerm_eq_true_iff t (bitsAssign x₁)).mp hev₁ l hl
          unfold evalLit bitsAssign at hlit ⊢
          rw [flipBit_getD_ne x₁ i l.var hne]
          exact hlit
        have hflip_dnf : evalDNF d (bitsAssign (flipBit x₁ i)) = true :=
          (evalDNF_eq_true_iff d _).mpr ⟨t, ht, hflip_term⟩
        have hp1 : (parityBits x₁ == target) = true := (List.mem_filter.mp hx₁).2
        have hp2 : (parityBits (flipBit x₁ i) == target) = true := by
          rw [← hcomp (flipBit x₁ i) (by rw [flipBit_length, hx₁len])]
          exact hflip_dnf
        rw [parityBits_flipBit x₁ i h1] at hp2
        cases hpx : parityBits x₁ <;> cases target <;> simp [hpx] at hp1 hp2
    rcases hmentions with ⟨l, hl, hvar⟩
    have hl1 := (evalTerm_eq_true_iff t (bitsAssign x₁)).mp hev₁ l hl
    have hl2 := (evalTerm_eq_true_iff t (bitsAssign x₂)).mp hev₂ l hl
    unfold evalLit bitsAssign at hl1 hl2
    rw [hvar] at hl1 hl2
    have hget1 : x₁.getD i false = x₁[i]'h1 := by simp [List.getD, h1]
    have hget2 : x₂.getD i false = x₂[i]'h2 := by simp [List.getD, h2]
    rw [hget1] at hl1
    rw [hget2] at hl2
    cases hln : l.neg <;> cases hx1v : x₁[i]'h1 <;> cases hx2v : x₂[i]'h2 <;>
      simp [hln, hx1v] at hl1 <;> simp [hln, hx2v] at hl2 <;> rfl

/-- **Explicit Exponential DNF Lower Bound for `PARITY_n`:**
Every DNF computing `PARITY_n` on `n`-bit inputs (`n ≥ 1`) requires at least `2 ^ (n - 1)` terms. -/
theorem parity_dnf_lower_bound (n : Nat) (hn : 1 ≤ n) (d : DNF)
    (hcomp : ∀ x : Bitstring, x.length = n → evalDNF d (bitsAssign x) = parityBits x) :
    2 ^ (n - 1) ≤ d.length :=
  parity_dnf_lower_bound_target n hn d true (fun x hx => by
    rw [hcomp x hx]; cases parityBits x <;> rfl)

/-- De Morgan dual of a `CNF`: negates every literal so `evalDNF (dualDNF φ) a = !(evalCNF φ a)`. -/
def dualDNF (φ : CNF) : DNF :=
  φ.map fun c => c.map fun l => ⟨l.var, !l.neg⟩

private theorem evalTerm_dualClause (c : Clause) (a : Assignment) :
    evalTerm (c.map fun l => ⟨l.var, !l.neg⟩) a = !(evalClause c a) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, evalTerm, List.all_cons, evalClause, Bool.not_or]
    have hlit : evalLit ⟨l.var, !l.neg⟩ a = !(evalLit l a) := by
      unfold evalLit
      cases l.neg <;> cases a l.var <;> rfl
    rw [hlit]
    unfold evalTerm at ih
    rw [ih]

theorem evalDNF_dualDNF (φ : CNF) (a : Assignment) :
    evalDNF (dualDNF φ) a = !(evalCNF φ a) := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [dualDNF, List.map_cons, evalDNF, List.any_cons, evalCNF, Bool.not_and]
    rw [evalTerm_dualClause c a]
    unfold dualDNF evalDNF at ih
    rw [ih]

/-- **Explicit Exponential CNF Lower Bound for `PARITY_n`:**
Every `CNF` computing `PARITY_n` on `n`-bit inputs (`n ≥ 1`) requires at least `2 ^ (n - 1)` clauses. -/
theorem parity_cnf_lower_bound (n : Nat) (hn : 1 ≤ n) (φ : CNF)
    (hcomp : ∀ x : Bitstring, x.length = n → evalCNF φ (bitsAssign x) = parityBits x) :
    2 ^ (n - 1) ≤ φ.length := by
  have hlen : (dualDNF φ).length = φ.length := List.length_map _
  rw [← hlen]
  apply parity_dnf_lower_bound_target n hn (dualDNF φ) false
  intro x hx
  rw [evalDNF_dualDNF, hcomp x hx]
  cases parityBits x <;> rfl

end Theory.Frontier.CircuitLowerBounds
