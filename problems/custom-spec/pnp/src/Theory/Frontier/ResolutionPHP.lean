import Core.Defs
import Theory.Ground.SAT

/-!
# Frontier — Proof Complexity: Resolution & Exponential `PHP_n` Lower Bound

Phase 3 concrete lower-bound milestone in propositional proof complexity
(Cook–Reckhow program toward `NP ≠ coNP ⇒ P ≠ NP`, operating outside
Relativization and Natural Proofs):

1. **Tree-Like Resolution (`TreeRes`, `TreeResRefutation`):**
   - Formalized directly over `Theory.Ground.SAT` (`Literal`, `Clause`, `CNF`).
   - `treeRes_sound`: every refutable CNF is unsatisfiable (`TreeResRefutation φ → ¬ Satisfiable φ`).
   - `php1_refutation`: explicit concrete refutation of `PHP_1` (`leaves = 3`, `size = 5`).
2. **Pigeonhole Principle CNF (`phpCNF n`):**
   - `n + 1` pigeons mapped to `n` holes; polynomial size (`phpCNF_size_le`: `≤ (n + 1) + n * (n + 1)^2`).
   - `phpCNF_unsat`: combinatorial proof that `¬ Satisfiable (phpCNF n)` for every `n : Nat`.
3. **Exponential Tree-Like Resolution Lower Bound (`treeRes_php_lower_bound`):**
   - Adversary / eager-matching game (Pudlák–Impagliazzo / Dantchev–Riis / Beyersdorff–Galesi–Lauria).
   - Proves that every tree-like Resolution refutation `π` of `phpCNF n` has
     `2 ^ (n / 2) ≤ π.leaves` and `2 ^ (n / 2 + 1) - 1 ≤ π.size`.

Pure core Lean 4 (no Mathlib imports), zero custom axioms.
-/

namespace Theory.Frontier.ResolutionPHP

open Core.Defs
open Theory.Ground.SAT

/-! ## Section 1: Tree-Like Resolution Proof System -/

/-- A tree-like Resolution derivation of clause `c` from CNF `φ`.
The `resolve` rule subsumes both standard binary resolution and clause weakening. -/
inductive TreeRes (φ : CNF) : Clause → Type where
  | axiom_ (c : Clause) (h : c ∈ φ) : TreeRes φ c
  | resolve (v : Nat) (c₁ c₂ c : Clause)
      (hsub₁ : ∀ l ∈ c₁, l = ⟨v, false⟩ ∨ l ∈ c)
      (hsub₂ : ∀ l ∈ c₂, l = ⟨v, true⟩ ∨ l ∈ c)
      (left : TreeRes φ c₁) (right : TreeRes φ c₂) : TreeRes φ c

/-- A tree-like Resolution refutation of `φ` derives the empty clause `[]`. -/
abbrev TreeResRefutation (φ : CNF) : Type := TreeRes φ []

/-- Number of axiom leaves in a tree-like Resolution derivation. -/
def TreeRes.leaves {φ : CNF} {c : Clause} : TreeRes φ c → Nat
  | .axiom_ _ _ => 1
  | .resolve _ _ _ _ _ _ l r => l.leaves + r.leaves

/-- Total number of nodes (leaves + resolution steps) in a tree-like Resolution derivation. -/
def TreeRes.size {φ : CNF} {c : Clause} : TreeRes φ c → Nat
  | .axiom_ _ _ => 1
  | .resolve _ _ _ _ _ _ l r => 1 + l.size + r.size

theorem TreeRes.leaves_pos {φ : CNF} {c : Clause} (π : TreeRes φ c) : 1 ≤ π.leaves := by
  induction π with
  | axiom_ _ _ => exact Nat.le_refl 1
  | resolve _ _ _ _ _ _ _ _ ihL ihR =>
    simp only [TreeRes.leaves]
    omega

theorem TreeRes.size_eq_two_mul_leaves_sub_one {φ : CNF} {c : Clause} (π : TreeRes φ c) :
    π.size = 2 * π.leaves - 1 := by
  induction π with
  | axiom_ _ _ => rfl
  | resolve _ _ _ _ _ _ l r ihL ihR =>
    have hL := l.leaves_pos
    have hR := r.leaves_pos
    simp only [TreeRes.size, TreeRes.leaves]
    omega

private theorem evalClause_eq_true_iff (c : Clause) (a : Assignment) :
    evalClause c a = true ↔ ∃ l ∈ c, evalLit l a = true := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨l', hl', hev⟩)
      · exact ⟨l, Or.inl rfl, h⟩
      · exact ⟨l', Or.inr hl', hev⟩
    · rintro ⟨l', rfl | hl', hev⟩
      · exact Or.inl hev
      · exact Or.inr ⟨l', hl', hev⟩

/-- Every clause derivable by `TreeRes` from `φ` is semantically implied by `φ`. -/
theorem treeRes_derives_sound {φ : CNF} {c : Clause} (π : TreeRes φ c)
    (a : Assignment) (hφ : evalCNF φ a = true) :
    evalClause c a = true := by
  induction π with
  | axiom_ c hc =>
    exact (evalCNF_eq_true_iff φ a).mp hφ c hc
  | resolve v c₁ c₂ c hsub₁ hsub₂ _ _ ihL ihR =>
    cases hav : a v with
    | false =>
      obtain ⟨l, hl, hev⟩ := (evalClause_eq_true_iff c₁ a).mp ihL
      rcases hsub₁ l hl with rfl | hmem
      · simp [evalLit, hav] at hev
      · exact (evalClause_eq_true_iff c a).mpr ⟨l, hmem, hev⟩
    | true =>
      obtain ⟨l, hl, hev⟩ := (evalClause_eq_true_iff c₂ a).mp ihR
      rcases hsub₂ l hl with rfl | hmem
      · simp [evalLit, hav] at hev
      · exact (evalClause_eq_true_iff c a).mpr ⟨l, hmem, hev⟩

/-- **Soundness of Tree-Like Resolution:** If `φ` has a tree-like Resolution refutation,
then `φ` is unsatisfiable. -/
theorem treeRes_sound {φ : CNF} (π : TreeResRefutation φ) : ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  have h := treeRes_derives_sound π a ha
  simp [evalClause] at h

/-! ## Section 2: Pigeonhole Principle CNF (`phpCNF`) -/

/-- Variable index representing "pigeon `i` sits in hole `j`" (`0 ≤ i ≤ n`, `0 ≤ j < n`). -/
def phpVar (n i j : Nat) : Nat :=
  i * n + j

/-- Pigeon axiom for pigeon `i`: pigeon `i` must occupy at least one hole `j < n`. -/
def pigeonClause (n i : Nat) : Clause :=
  (List.range n).map fun j => ⟨phpVar n i j, false⟩

/-- All pigeon axioms for `n + 1` pigeons and `n` holes. -/
def pigeonClauses (n : Nat) : CNF :=
  (List.range (n + 1)).map (pigeonClause n)

/-- All hole axioms: no two distinct pigeons `i₁ < i₂` may share the same hole `j`. -/
def holeClauses (n : Nat) : CNF :=
  (List.range n).flatMap fun j =>
    (List.range (n + 1)).flatMap fun i₁ =>
      (List.range (n + 1)).flatMap fun i₂ =>
        if i₁ < i₂ then [[⟨phpVar n i₁ j, true⟩, ⟨phpVar n i₂ j, true⟩]] else []

/-- The propositional Pigeonhole Principle `PHP_n` (`n + 1` pigeons into `n` holes). -/
def phpCNF (n : Nat) : CNF :=
  pigeonClauses n ++ holeClauses n

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    have hmul : (xs.length + 1) * k = xs.length * k + k := Nat.succ_mul xs.length k
    omega

/-- `phpCNF n` has polynomial (cubic) size in `n`. -/
theorem phpCNF_size_le (n : Nat) :
    (phpCNF n).length ≤ (n + 1) + n * ((n + 1) * (n + 1)) := by
  unfold phpCNF pigeonClauses holeClauses
  rw [List.length_append, List.length_map, List.length_range]
  have hholes :
      ((List.range n).flatMap fun j =>
        (List.range (n + 1)).flatMap fun i₁ =>
          (List.range (n + 1)).flatMap fun i₂ =>
            if i₁ < i₂ then [([Literal.mk (phpVar n i₁ j) true, Literal.mk (phpVar n i₂ j) true] : Clause)] else []).length ≤
      n * ((n + 1) * (n + 1)) := by
    have h := length_flatMap_le (List.range n)
      (fun j => (List.range (n + 1)).flatMap fun i₁ =>
        (List.range (n + 1)).flatMap fun i₂ =>
          if i₁ < i₂ then [([Literal.mk (phpVar n i₁ j) true, Literal.mk (phpVar n i₂ j) true] : Clause)] else [])
      ((n + 1) * (n + 1)) (fun j _ => by
      have h1 := length_flatMap_le (List.range (n + 1))
        (fun i₁ => (List.range (n + 1)).flatMap fun i₂ =>
          if i₁ < i₂ then [([Literal.mk (phpVar n i₁ j) true, Literal.mk (phpVar n i₂ j) true] : Clause)] else [])
        (n + 1) (fun i₁ _ => by
        have h2 := length_flatMap_le (List.range (n + 1))
          (fun i₂ => if i₁ < i₂ then [([Literal.mk (phpVar n i₁ j) true, Literal.mk (phpVar n i₂ j) true] : Clause)] else [])
          1 (fun i₂ _ => by split <;> simp)
        rw [List.length_range, Nat.mul_one] at h2
        exact h2)
      rw [List.length_range] at h1
      exact h1)
    rw [List.length_range] at h
    exact h
  omega

/-- Finite combinatorial Pigeonhole Principle: there is no injection from `{0..n}` to `{0..n-1}`. -/
private theorem no_inj_succ_to_self :
    ∀ (n : Nat) (f : Nat → Nat),
      (∀ i < n + 1, f i < n) →
      (∀ i₁ < n + 1, ∀ i₂ < n + 1, f i₁ = f i₂ → i₁ = i₂) →
      False
  | 0, f, hlt, _ => by
    have := hlt 0 (by omega)
    omega
  | n + 1, f, hlt, hinj => by
    by_cases htop : f (n + 1) = n
    · apply no_inj_succ_to_self n f
      · intro i hi
        have hlti := hlt i (by omega)
        have hne : f i ≠ n := by
          intro heq
          have := hinj i (by omega) (n + 1) (by omega) (heq.trans htop.symm)
          omega
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        exact hinj i₁ (by omega) i₂ (by omega) heq
    · let g : Nat → Nat := fun i => if f i = n then f (n + 1) else f i
      have htop_lt : f (n + 1) < n := by
        have := hlt (n + 1) (by omega)
        omega
      apply no_inj_succ_to_self n g
      · intro i hi
        dsimp only [g]
        split
        · exact htop_lt
        · rename_i hne
          have := hlt i (by omega)
          omega
      · intro i₁ hi₁ i₂ hi₂ heq
        dsimp only [g] at heq
        split at heq <;> split at heq
        · rename_i h1 h2
          exact hinj i₁ (by omega) i₂ (by omega) (h1.trans h2.symm)
        · rename_i _ h2
          have := hinj (n + 1) (by omega) i₂ (by omega) heq
          omega
        · rename_i h1 _
          have := hinj i₁ (by omega) (n + 1) (by omega) heq
          omega
        · exact hinj i₁ (by omega) i₂ (by omega) heq

/-- **Combinatorial Unsatisfiability of `PHP_n`:** `phpCNF n` is unsatisfiable for every `n`. -/
theorem phpCNF_unsat (n : Nat) : ¬ Satisfiable (phpCNF n) := by
  rintro ⟨a, ha⟩
  have hcl := (evalCNF_eq_true_iff (phpCNF n) a).mp ha
  have hpig : ∀ i < n + 1, ∃ j < n, a (phpVar n i j) = true := by
    intro i hi
    have hmem : pigeonClause n i ∈ phpCNF n := by
      unfold phpCNF pigeonClauses
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    obtain ⟨l, hl, hev⟩ := (evalClause_eq_true_iff (pigeonClause n i) a).mp (hcl _ hmem)
    unfold pigeonClause at hl
    rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, hev⟩
  have hhole : ∀ j < n, ∀ i₁ < n + 1, ∀ i₂ < n + 1, i₁ < i₂ →
      ¬ (a (phpVar n i₁ j) = true ∧ a (phpVar n i₂ j) = true) := by
    intro j hj i₁ hi₁ i₂ hi₂ hlt ⟨h1, h2⟩
    have hmem : [⟨phpVar n i₁ j, true⟩, ⟨phpVar n i₂ j, true⟩] ∈ phpCNF n := by
      unfold phpCNF holeClauses
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨i₁, List.mem_range.mpr hi₁, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨i₂, List.mem_range.mpr hi₂, ?_⟩
      simp [hlt]
    have hev := hcl _ hmem
    simp [evalClause, evalLit, h1, h2] at hev
  -- Pick a hole for each pigeon computably via `List.find?`
  let f : Nat → Nat := fun i =>
    match (List.range n).find? (fun j => a (phpVar n i j)) with
    | some j => j
    | none => 0
  have hf_spec : ∀ i < n + 1, f i < n ∧ a (phpVar n i (f i)) = true := by
    intro i hi
    obtain ⟨j₀, hj₀, ha₀⟩ := hpig i hi
    dsimp only [f]
    cases hfind : (List.range n).find? (fun j => a (phpVar n i j)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind j₀ (List.mem_range.mpr hj₀)
      exact hfalse ha₀
    | some j =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hsat := List.find?_some hfind
      exact ⟨List.mem_range.mp hmem, hsat⟩
  apply no_inj_succ_to_self n f (fun i hi => (hf_spec i hi).1)
  intro i₁ hi₁ i₂ hi₂ heq
  rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq' | hgt
  · exfalso
    exact hhole (f i₁) (hf_spec i₁ hi₁).1 i₁ hi₁ i₂ hi₂ hlt
      ⟨(hf_spec i₁ hi₁).2, heq ▸ (hf_spec i₂ hi₂).2⟩
  · exact heq'
  · exfalso
    exact hhole (f i₂) (hf_spec i₂ hi₂).1 i₂ hi₂ i₁ hi₁ hgt
      ⟨(hf_spec i₂ hi₂).2, heq.symm ▸ (hf_spec i₁ hi₁).2⟩

/-- Explicit concrete `TreeResRefutation` of `phpCNF 1` (`leaves = 3`, `size = 5`). -/
def php1_refutation : TreeResRefutation (phpCNF 1) :=
  let c0 : Clause := [⟨phpVar 1 0 0, false⟩]
  let c1 : Clause := [⟨phpVar 1 1 0, false⟩]
  let h01 : Clause := [⟨phpVar 1 0 0, true⟩, ⟨phpVar 1 1 0, true⟩]
  let d0 : TreeRes (phpCNF 1) c0 := .axiom_ c0 (by decide)
  let d1 : TreeRes (phpCNF 1) c1 := .axiom_ c1 (by decide)
  let dh : TreeRes (phpCNF 1) h01 := .axiom_ h01 (by decide)
  let step1 : TreeRes (phpCNF 1) [⟨phpVar 1 1 0, true⟩] :=
    .resolve (phpVar 1 0 0) c0 h01 [⟨phpVar 1 1 0, true⟩]
      (by intro l hl; simp [c0] at hl; left; exact hl)
      (by
        intro l hl
        simp only [h01, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · left; rfl
        · right; simp)
      d0 dh
  .resolve (phpVar 1 1 0) c1 [⟨phpVar 1 1 0, true⟩] []
    (by intro l hl; simp [c1] at hl; left; exact hl)
    (by intro l hl; simp at hl; left; exact hl)
    d1 step1

/-! ## Section 3: Exponential Tree-Like Resolution Lower Bound for `PHP_n` -/

/-- Adversary state maintaining a partial matching `matched` of pigeons to holes
and a list of forbidden `(pigeon, hole)` edges `forbid`. -/
structure AdvState (n : Nat) where
  matched : List (Nat × Nat)
  forbid : List (Nat × Nat)

/-- Pigeon `i` is matched in `M`. -/
def pigeonMatched (M : List (Nat × Nat)) (i : Nat) : Prop :=
  ∃ j, (i, j) ∈ M

/-- Hole `j` is matched in `M`. -/
def holeMatched (M : List (Nat × Nat)) (j : Nat) : Prop :=
  ∃ i, (i, j) ∈ M

/-- Number of holes `j < n` explicitly forbidden for pigeon `i` in `F`. -/
def forbidCount (n : Nat) (F : List (Nat × Nat)) (i : Nat) : Nat :=
  ((List.range n).filter (fun j => decide ((i, j) ∈ F))).length

/-- Invariant maintained by the eager-matching adversary on `PHP_n`:
- `matched` is a valid partial injection from `{0..n}` to `{0..n-1}` of size `≤ n / 2`,
- `matched` is disjoint from `forbid`,
- every unmatched pigeon has strictly fewer than `n / 2` forbidden holes. -/
structure ValidState (n : Nat) (st : AdvState n) : Prop where
  bounds : ∀ p ∈ st.matched, p.1 < n + 1 ∧ p.2 < n
  pigeon_uniq : ∀ i j₁ j₂, (i, j₁) ∈ st.matched → (i, j₂) ∈ st.matched → j₁ = j₂
  hole_uniq : ∀ i₁ i₂ j, (i₁, j) ∈ st.matched → (i₂, j) ∈ st.matched → i₁ = i₂
  nodup : st.matched.Nodup
  disjoint : ∀ p ∈ st.matched, p ∉ st.forbid
  size_le : st.matched.length ≤ n / 2
  forbid_lt : ∀ i < n + 1, ¬ pigeonMatched st.matched i → forbidCount n st.forbid i < n / 2

/-- Adversary falsification relation on literals:
- For `l.var < (n + 1) * n` representing `(i, j) = (l.var / n, l.var % n)`:
  - `¬p_{i,j}` is falsified iff `(i, j) ∈ matched`.
  - `p_{i,j}` is falsified iff `i` is matched elsewhere, `j` is matched elsewhere, or `(i, j) ∈ forbid`.
- Out-of-range variables `l.var ≥ (n + 1) * n` are fixed to `false` (positive falsified, negative not). -/
def falsifiesLit (n : Nat) (st : AdvState n) (l : Literal) : Prop :=
  if l.var < (n + 1) * n then
    let i := l.var / n
    let j := l.var % n
    if l.neg then (i, j) ∈ st.matched
    else (∃ j', j' ≠ j ∧ (i, j') ∈ st.matched) ∨
         (∃ i', i' ≠ i ∧ (i', j) ∈ st.matched) ∨
         (i, j) ∈ st.forbid
  else
    l.neg = false

/-- Adversary falsifies clause `c` if it falsifies every literal in `c`. -/
def falsifiesClause (n : Nat) (st : AdvState n) (c : Clause) : Prop :=
  ∀ l ∈ c, falsifiesLit n st l

private theorem falsifiesLit_mono {n : Nat} {st₁ st₂ : AdvState n}
    (hM : ∀ p ∈ st₁.matched, p ∈ st₂.matched)
    (hF : ∀ p ∈ st₁.forbid, p ∈ st₂.forbid)
    {l : Literal} (hf : falsifiesLit n st₁ l) :
    falsifiesLit n st₂ l := by
  unfold falsifiesLit at hf ⊢
  split at hf
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    split at hf
    · rename_i hneg
      simp only [hneg, ↓reduceIte]
      exact hM _ hf
    · rename_i hpos
      simp only [hpos]
      rcases hf with ⟨j', hne, hm⟩ | ⟨i', hne, hm⟩ | hfb
      · exact Or.inl ⟨j', hne, hM _ hm⟩
      · exact Or.inr (Or.inl ⟨i', hne, hM _ hm⟩)
      · exact Or.inr (Or.inr (hF _ hfb))
  · rename_i hge
    simp only [hge, ↓reduceIte]
    exact hf

private theorem falsifiesClause_mono {n : Nat} {st₁ st₂ : AdvState n}
    (hM : ∀ p ∈ st₁.matched, p ∈ st₂.matched)
    (hF : ∀ p ∈ st₁.forbid, p ∈ st₂.forbid)
    {c : Clause} (hf : falsifiesClause n st₁ c) :
    falsifiesClause n st₂ c :=
  fun l hl => falsifiesLit_mono hM hF (hf l hl)

/-! ### Counting Helpers for Finding Free Holes -/

private theorem filter_length_add_not {α : Type} (xs : List α) (P : α → Bool) :
    (xs.filter P).length + (xs.filter (fun x => !P x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : P x <;> simp [List.filter, h] <;> omega

private theorem filter_or_length_le {α : Type} (xs : List α) (P Q : α → Bool) :
    (xs.filter (fun x => P x || Q x)).length ≤ (xs.filter P).length + (xs.filter Q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hP : P x <;> cases hQ : Q x <;> simp [List.filter, hP, hQ] <;> omega

private theorem filter_eq_range_length_le (n k : Nat) :
    ((List.range n).filter (fun j => decide (j = k))).length ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : n = k
    · subst h
      have hemp : (List.range n).filter (fun j => decide (j = n)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hlt := List.mem_range.mp hx
        simp [Nat.ne_of_lt hlt]
      simp [hemp]
    · simp [h, ih]

private theorem holeMatched_filter_length_le (n : Nat) (M : List (Nat × Nat)) :
    ((List.range n).filter (fun j => decide (M.any (fun p => p.2 == j)))).length ≤ M.length := by
  induction M with
  | nil => simp
  | cons p ps ih =>
    have hsub : ∀ j ∈ List.range n,
        decide ((p :: ps).any (fun q => q.2 == j)) =
        (decide (j = p.2) || decide (ps.any (fun q => q.2 == j))) := by
      intro j _
      by_cases h1 : j = p.2
      · subst h1; simp [List.any_cons]
      · have hbeq : (p.2 == j) = false := beq_false_of_ne (Ne.symm h1)
        cases hb : ps.any (fun q => q.2 == j)
        · simp [List.any_cons, hbeq, h1, hb]
        · simp [List.any_cons, hb]
    have hcongr :
        (List.range n).filter (fun j => decide ((p :: ps).any (fun q => q.2 == j))) =
        (List.range n).filter (fun j => decide (j = p.2) || decide (ps.any (fun q => q.2 == j))) :=
      List.filter_congr hsub
    rw [hcongr]
    have hor := filter_or_length_le (List.range n) (fun j => decide (j = p.2))
      (fun j => decide (ps.any (fun q => q.2 == j)))
    have h1 := filter_eq_range_length_le n p.2
    simp only [List.length_cons]
    omega

private theorem exists_free_hole (n : Nat) (M F : List (Nat × Nat)) (i : Nat)
    (hlt : M.length + forbidCount n F i < n) :
    ∃ j < n, ¬ holeMatched M j ∧ (i, j) ∉ F := by
  let P : Nat → Bool := fun j => decide (M.any (fun p => p.2 == j)) || decide ((i, j) ∈ F)
  have hP_le : ((List.range n).filter P).length < n := by
    have hor := filter_or_length_le (List.range n)
      (fun j => decide (M.any (fun p => p.2 == j)))
      (fun j => decide ((i, j) ∈ F))
    have hM := holeMatched_filter_length_le n M
    unfold forbidCount at hlt
    dsimp only [P]
    omega
  have hnot_pos : 0 < ((List.range n).filter (fun j => !P j)).length := by
    have hsum := filter_length_add_not (List.range n) P
    rw [List.length_range] at hsum
    omega
  cases hlist : (List.range n).filter (fun j => !P j) with
  | nil => simp [hlist] at hnot_pos
  | cons j js =>
    have hmem := List.mem_filter.mp (hlist ▸ List.mem_cons_self)
    have hj_lt : j < n := List.mem_range.mp hmem.1
    have hj_notP : P j = false := by
      have := hmem.2
      cases h : P j <;> simp [h] at this ⊢
    dsimp only [P] at hj_notP
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hj_notP
    refine ⟨j, hj_lt, ?_, hj_notP.2⟩
    rintro ⟨i', hi'⟩
    apply hj_notP.1
    exact List.any_eq_true.mpr ⟨(i', j), hi', by simp⟩

private theorem exists_free_hole_ne (n : Nat) (M F : List (Nat × Nat)) (i j₀ : Nat)
    (hlt : M.length + forbidCount n F i + 1 < n) :
    ∃ j < n, j ≠ j₀ ∧ ¬ holeMatched M j ∧ (i, j) ∉ F := by
  let P₁ : Nat → Bool := fun j => decide (M.any (fun p => p.2 == j)) || decide ((i, j) ∈ F)
  let P : Nat → Bool := fun j => P₁ j || decide (j = j₀)
  have hP_le : ((List.range n).filter P).length < n := by
    have hor1 := filter_or_length_le (List.range n) P₁ (fun j => decide (j = j₀))
    have hor2 := filter_or_length_le (List.range n)
      (fun j => decide (M.any (fun p => p.2 == j)))
      (fun j => decide ((i, j) ∈ F))
    have hM := holeMatched_filter_length_le n M
    have h1 := filter_eq_range_length_le n j₀
    unfold forbidCount at hlt
    dsimp only [P, P₁] at hor1 ⊢
    omega
  have hnot_pos : 0 < ((List.range n).filter (fun j => !P j)).length := by
    have hsum := filter_length_add_not (List.range n) P
    rw [List.length_range] at hsum
    omega
  cases hlist : (List.range n).filter (fun j => !P j) with
  | nil => simp [hlist] at hnot_pos
  | cons j js =>
    have hmem := List.mem_filter.mp (hlist ▸ List.mem_cons_self)
    have hj_lt : j < n := List.mem_range.mp hmem.1
    have hj_notP : P j = false := by
      have := hmem.2
      cases h : P j <;> simp [h] at this ⊢
    dsimp only [P, P₁] at hj_notP
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hj_notP
    refine ⟨j, hj_lt, hj_notP.2, ?_, hj_notP.1.2⟩
    rintro ⟨i', hi'⟩
    apply hj_notP.1.1
    exact List.any_eq_true.mpr ⟨(i', j), hi', by simp⟩

/-! ### `phpVar` Arithmetic & Axiom Non-Falsification -/

private theorem phpVar_lt (n i j : Nat) (hi : i < n + 1) (hj : j < n) :
    phpVar n i j < (n + 1) * n := by
  unfold phpVar
  have h1 : i * n + j < i * n + n := by omega
  have h2 : i * n + n = (i + 1) * n := (Nat.succ_mul i n).symm
  have h3 : (i + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
  omega

private theorem phpVar_div_mod (n i j : Nat) (hj : j < n) :
    phpVar n i j / n = i ∧ phpVar n i j % n = j := by
  unfold phpVar
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private theorem validState_not_falsifies_axiom {n : Nat} {st : AdvState n}
    (hv : ValidState n st) (hlt : st.matched.length < n / 2)
    {c : Clause} (hc : c ∈ phpCNF n) :
    ¬ falsifiesClause n st c := by
  intro hf
  have hn2 : 2 ≤ n := by omega
  unfold phpCNF at hc
  rcases List.mem_append.mp hc with hpig | hhole
  · -- Pigeon axiom `pigeonClause n i`
    unfold pigeonClauses at hpig
    rcases List.mem_map.mp hpig with ⟨i, hi, rfl⟩
    have hi_lt : i < n + 1 := List.mem_range.mp hi
    by_cases hm : pigeonMatched st.matched i
    · rcases hm with ⟨j, hij⟩
      have hj_lt : j < n := (hv.bounds (i, j) hij).2
      have hl_mem : ⟨phpVar n i j, false⟩ ∈ pigeonClause n i :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩
      have hfl := hf _ hl_mem
      have hvlt := phpVar_lt n i j hi_lt hj_lt
      have hdm := phpVar_div_mod n i j hj_lt
      unfold falsifiesLit at hfl
      simp only [hvlt, ↓reduceIte, hdm.1, hdm.2] at hfl
      rcases hfl with ⟨j', hne, hij'⟩ | ⟨i', hne, hi'j⟩ | hfb
      · exact hne (hv.pigeon_uniq i j' j hij' hij)
      · exact hne (hv.hole_uniq i' i j hi'j hij)
      · exact hv.disjoint (i, j) hij hfb
    · have hfc : forbidCount n st.forbid i < n / 2 := hv.forbid_lt i hi_lt hm
      obtain ⟨j, hj_lt, hfree_h, hfree_f⟩ := exists_free_hole n st.matched st.forbid i (by omega)
      have hl_mem : ⟨phpVar n i j, false⟩ ∈ pigeonClause n i :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩
      have hfl := hf _ hl_mem
      have hvlt := phpVar_lt n i j hi_lt hj_lt
      have hdm := phpVar_div_mod n i j hj_lt
      unfold falsifiesLit at hfl
      simp only [hvlt, ↓reduceIte, hdm.1, hdm.2] at hfl
      rcases hfl with ⟨j', _, hij'⟩ | ⟨i', _, hi'j⟩ | hfb
      · exact hm ⟨j', hij'⟩
      · exact hfree_h ⟨i', hi'j⟩
      · exact hfree_f hfb
  · -- Hole axiom `[¬p_{i₁,j}, ¬p_{i₂,j}]`
    unfold holeClauses at hhole
    rw [List.mem_flatMap] at hhole
    rcases hhole with ⟨j, hj, hhole⟩
    rw [List.mem_flatMap] at hhole
    rcases hhole with ⟨i₁, hi₁, hhole⟩
    rw [List.mem_flatMap] at hhole
    rcases hhole with ⟨i₂, hi₂, hhole⟩
    split at hhole
    · rename_i hlt12
      simp only [List.mem_singleton] at hhole
      subst hhole
      have hj_lt : j < n := List.mem_range.mp hj
      have hi₁_lt : i₁ < n + 1 := List.mem_range.mp hi₁
      have hi₂_lt : i₂ < n + 1 := List.mem_range.mp hi₂
      have hf1 := hf ⟨phpVar n i₁ j, true⟩ (by simp)
      have hf2 := hf ⟨phpVar n i₂ j, true⟩ (by simp)
      have hv1 := phpVar_lt n i₁ j hi₁_lt hj_lt
      have hv2 := phpVar_lt n i₂ j hi₂_lt hj_lt
      have hdm1 := phpVar_div_mod n i₁ j hj_lt
      have hdm2 := phpVar_div_mod n i₂ j hj_lt
      unfold falsifiesLit at hf1 hf2
      simp only [hv1, hv2, ↓reduceIte, hdm1.1, hdm1.2, hdm2.1, hdm2.2] at hf1 hf2
      have heq := hv.hole_uniq i₁ i₂ j hf1 hf2
      omega
    · simp at hhole

/-! ### `forbidCount` Update Lemmas & Main Inductive Bound -/

private theorem forbidCount_cons_ne (n i i' j : Nat) (F : List (Nat × Nat)) (hne : i' ≠ i) :
    forbidCount n ((i, j) :: F) i' = forbidCount n F i' := by
  unfold forbidCount
  congr 1
  apply List.filter_congr
  intro k _
  simp only [List.mem_cons, Prod.mk.injEq, hne, false_and, false_or]

private theorem forbidCount_cons_le (n i j : Nat) (F : List (Nat × Nat)) :
    forbidCount n ((i, j) :: F) i ≤ forbidCount n F i + 1 := by
  unfold forbidCount
  have hcongr :
      (List.range n).filter (fun k => decide ((i, k) ∈ (i, j) :: F)) =
      (List.range n).filter (fun k => decide (k = j) || decide ((i, k) ∈ F)) := by
    apply List.filter_congr
    intro k _
    simp only [List.mem_cons, Prod.mk.injEq, true_and]
    by_cases h1 : k = j <;> by_cases h2 : (i, k) ∈ F <;> simp [h1, h2]
  rw [hcongr]
  have hor := filter_or_length_le (List.range n) (fun k => decide (k = j)) (fun k => decide ((i, k) ∈ F))
  have h1 := filter_eq_range_length_le n j
  omega

private theorem validState_add_match {n : Nat} {st : AdvState n}
    (hv : ValidState n st) (hlt : st.matched.length < n / 2)
    {i j : Nat} (hi : i < n + 1) (hj : j < n)
    (hpm : ¬ pigeonMatched st.matched i) (hhm : ¬ holeMatched st.matched j)
    (hfb : (i, j) ∉ st.forbid) :
    ValidState n ⟨(i, j) :: st.matched, st.forbid⟩ where
  bounds := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hi, hj⟩
    · exact hv.bounds p hmem
  pigeon_uniq := by
    intro i' j₁ j₂ h1 h2
    rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · cases h1; exact absurd ⟨j₂, h2⟩ hpm
    · cases h2; exact absurd ⟨j₁, h1⟩ hpm
    · exact hv.pigeon_uniq i' j₁ j₂ h1 h2
  hole_uniq := by
    intro i₁ i₂ j' h1 h2
    rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).1
    · cases h1; exact absurd ⟨i₂, h2⟩ hhm
    · cases h2; exact absurd ⟨i₁, h1⟩ hhm
    · exact hv.hole_uniq i₁ i₂ j' h1 h2
  nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hmem => hpm ⟨j, hmem⟩, hv.nodup⟩
  disjoint := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hfb
    · exact hv.disjoint p hmem
  size_le := by
    simp only [List.length_cons]
    omega
  forbid_lt := by
    intro i' hi' hpm'
    apply hv.forbid_lt i' hi'
    rintro ⟨j', hj'⟩
    exact hpm' ⟨j', List.mem_cons_of_mem _ hj'⟩

private theorem treeRes_php_leaves_ge (n : Nat) :
    ∀ {c : Clause} (π : TreeRes (phpCNF n) c) (st : AdvState n),
      ValidState n st → falsifiesClause n st c →
      2 ^ (n / 2 - st.matched.length) ≤ π.leaves := by
  intro c π
  induction π with
  | axiom_ c hc =>
    intro st hv hf
    by_cases hfull : st.matched.length = n / 2
    · rw [hfull, Nat.sub_self, Nat.pow_zero]
      exact Nat.le_refl 1
    · exfalso
      have hlt : st.matched.length < n / 2 := by have := hv.size_le; omega
      exact validState_not_falsifies_axiom hv hlt hc hf
  | resolve v c₁ c₂ c hsub₁ hsub₂ left right ihL ihR =>
    intro st hv hf
    by_cases hfull : st.matched.length = n / 2
    · rw [hfull, Nat.sub_self, Nat.pow_zero]
      exact (TreeRes.resolve v c₁ c₂ c hsub₁ hsub₂ left right).leaves_pos
    · have hlt : st.matched.length < n / 2 := by have := hv.size_le; omega
      have hn_pos : 0 < n := by omega
      simp only [TreeRes.leaves]
      by_cases hv_range : v < (n + 1) * n
      · let i := v / n
        let j := v % n
        have hi_lt : i < n + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj_lt : j < n := Nat.mod_lt v hn_pos
        by_cases hmem : (i, j) ∈ st.matched
        · -- Case 1: `(i, j)` already matched → `st` falsifies `c₂`
          have hf₂ : falsifiesClause n st c₂ := by
            intro l hl
            rcases hsub₂ l hl with rfl | hlc
            · unfold falsifiesLit
              simp only [hv_range, ↓reduceIte]
              exact hmem
            · exact hf l hlc
          have := ihR st hv hf₂
          omega
        · by_cases hforced : pigeonMatched st.matched i ∨ holeMatched st.matched j ∨ (i, j) ∈ st.forbid
          · -- Case 2: `p_{i,j} = false` forced → `st` falsifies `c₁`
            have hf₁ : falsifiesClause n st c₁ := by
              intro l hl
              rcases hsub₁ l hl with rfl | hlc
              · unfold falsifiesLit
                simp only [hv_range, ↓reduceIte]
                rcases hforced with ⟨j', hj'⟩ | ⟨i', hi'⟩ | hfb
                · exact Or.inl ⟨j', fun h => hmem (by dsimp only [j]; rw [← h]; exact hj'), hj'⟩
                · exact Or.inr (Or.inl ⟨i', fun h => hmem (by dsimp only [i]; rw [← h]; exact hi'), hi'⟩)
                · exact Or.inr (Or.inr hfb)
              · exact hf l hlc
            have := ihL st hv hf₁
            omega
          · -- Case 3: neither `i` nor `j` matched, and `(i, j) ∉ st.forbid`
            have hpm : ¬ pigeonMatched st.matched i := fun h => hforced (Or.inl h)
            have hhm : ¬ holeMatched st.matched j := fun h => hforced (Or.inr (Or.inl h))
            have hfb : (i, j) ∉ st.forbid := fun h => hforced (Or.inr (Or.inr h))
            have hfc_lt : forbidCount n st.forbid i < n / 2 := hv.forbid_lt i hi_lt hpm
            by_cases hroom : forbidCount n st.forbid i + 1 < n / 2
            · -- Subcase 3a: room to forbid `(i, j)` without matching `i`
              let st' : AdvState n := ⟨st.matched, (i, j) :: st.forbid⟩
              have hv' : ValidState n st' :=
                { bounds := hv.bounds
                  pigeon_uniq := hv.pigeon_uniq
                  hole_uniq := hv.hole_uniq
                  nodup := hv.nodup
                  disjoint := by
                    intro p hp hmem'
                    rcases List.mem_cons.mp hmem' with rfl | hmem''
                    · exact hmem hp
                    · exact hv.disjoint p hp hmem''
                  size_le := hv.size_le
                  forbid_lt := by
                    intro i' hi' hpm'
                    by_cases heq : i' = i
                    · subst heq
                      have := forbidCount_cons_le n i j st.forbid
                      dsimp only [st']
                      omega
                    · rw [forbidCount_cons_ne n i i' j st.forbid heq]
                      exact hv.forbid_lt i' hi' hpm' }
              have hf₁ : falsifiesClause n st' c₁ := by
                intro l hl
                rcases hsub₁ l hl with rfl | hlc
                · unfold falsifiesLit
                  simp only [hv_range, ↓reduceIte]
                  exact Or.inr (Or.inr List.mem_cons_self)
                · exact @falsifiesLit_mono n st st' (fun _ hp => hp) (fun _ hp => List.mem_cons_of_mem _ hp) l (hf l hlc)
              have := ihL st' hv' hf₁
              dsimp only [st'] at this
              omega
            · -- Subcase 3b: `forbidCount n st.forbid i + 1 = n / 2` — branch both sides!
              -- Right branch: match `(i, j)`
              let stR : AdvState n := ⟨(i, j) :: st.matched, st.forbid⟩
              have hvR : ValidState n stR := validState_add_match hv hlt hi_lt hj_lt hpm hhm hfb
              have hfR : falsifiesClause n stR c₂ := by
                intro l hl
                rcases hsub₂ l hl with rfl | hlc
                · unfold falsifiesLit
                  simp only [hv_range, ↓reduceIte]
                  exact List.mem_cons_self
                · exact @falsifiesLit_mono n st stR (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp) l (hf l hlc)
              have hR := ihR stR hvR hfR
              -- Left branch: eagerly match `i` to a free hole `j* ≠ j`
              obtain ⟨jStar, hjStar_lt, hjStar_ne, hjStar_hm, hjStar_fb⟩ :=
                exists_free_hole_ne n st.matched st.forbid i j (by omega)
              let stL : AdvState n := ⟨(i, jStar) :: st.matched, st.forbid⟩
              have hvL : ValidState n stL :=
                validState_add_match hv hlt hi_lt hjStar_lt hpm hjStar_hm hjStar_fb
              have hfL : falsifiesClause n stL c₁ := by
                intro l hl
                rcases hsub₁ l hl with rfl | hlc
                · unfold falsifiesLit
                  simp only [hv_range, ↓reduceIte]
                  exact Or.inl ⟨jStar, hjStar_ne, List.mem_cons_self⟩
                · exact @falsifiesLit_mono n st stL (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp) l (hf l hlc)
              have hL := ihL stL hvL hfL
              dsimp only [stL, stR] at hL hR
              simp only [List.length_cons] at hL hR
              have hpow : 2 ^ (n / 2 - st.matched.length) =
                  2 ^ (n / 2 - (st.matched.length + 1)) + 2 ^ (n / 2 - (st.matched.length + 1)) := by
                have hsub : n / 2 - st.matched.length = (n / 2 - (st.matched.length + 1)) + 1 := by omega
                rw [hsub, Nat.pow_succ]
                omega
              omega
      · -- Out-of-range variable `v ≥ (n + 1) * n`: positive literal is always falsified
        have hf₁ : falsifiesClause n st c₁ := by
          intro l hl
          rcases hsub₁ l hl with rfl | hlc
          · unfold falsifiesLit
            simp only [hv_range, ↓reduceIte]
          · exact hf l hlc
        have := ihL st hv hf₁
        omega

/-- **Exponential Tree-Like Resolution Lower Bound for `PHP_n`:**
Every tree-like Resolution refutation `π` of the polynomial-size formula `phpCNF n`
has at least `2 ^ (n / 2)` leaves and at least `2 ^ (n / 2 + 1) - 1` total nodes. -/
theorem treeRes_php_lower_bound (n : Nat) (π : TreeResRefutation (phpCNF n)) :
    2 ^ (n / 2) ≤ π.leaves ∧ 2 ^ (n / 2 + 1) - 1 ≤ π.size := by
  by_cases hn : n / 2 = 0
  · have hpos := π.leaves_pos
    have hsz := π.size_eq_two_mul_leaves_sub_one
    rw [hn]
    simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
    omega
  · let st₀ : AdvState n := ⟨[], []⟩
    have hv₀ : ValidState n st₀ :=
      { bounds := by intro p hp; cases hp
        pigeon_uniq := by intro _ _ _ h; cases h
        hole_uniq := by intro _ _ _ h; cases h
        nodup := List.nodup_nil
        disjoint := by intro _ h; cases h
        size_le := Nat.zero_le _
        forbid_lt := by
          intro i _ _
          have h0 : forbidCount n st₀.forbid i = 0 := by
            unfold forbidCount
            have : (List.range n).filter (fun _ => false) = [] := by
              induction List.range n <;> simp [*]
            simp [st₀, this]
          omega }
    have hf₀ : falsifiesClause n st₀ [] := by intro l hl; cases hl
    have hleaves := treeRes_php_leaves_ge n π st₀ hv₀ hf₀
    simp only [st₀, List.length_nil, Nat.sub_zero] at hleaves
    have hsz := π.size_eq_two_mul_leaves_sub_one
    have hpow : 2 ^ (n / 2 + 1) = 2 * 2 ^ (n / 2) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

end Theory.Frontier.ResolutionPHP
