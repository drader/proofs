import Core.Defs
import Theory.Ground.SAT
import Theory.Frontier.ResolutionPHP

/-!
# Frontier — Proof Complexity: General (DAG) Resolution & Ben-Sasson–Wigderson Size–Width Trade-off

Milestone 7c extends Milestone 7a (`Theory.Frontier.ResolutionPHP`) from tree-like
Resolution to **General (DAG-like) Resolution** and proves the celebrated
**Ben-Sasson–Wigderson (2001) Size–Width Trade-off Theorems** in pure core Lean 4:

1. **Clause Width & General (DAG-like) Resolution (`DagDer`, `DagResRefutation`):**
   - Duplicate-free clause width (`clauseWidth`, `cnfWidth`) with subset monotonicity.
   - General DAG-like Resolution derivations (`DagDer φ lines`, `DagResRefutation φ`)
     allowing arbitrary clause reuse, weakening, and binary resolution.
   - `dagRes_sound`: every DAG-refutable CNF is unsatisfiable.
   - `treeRes_to_dagRes`: every `TreeResRefutation φ` embeds into `DagResRefutation φ`
     with identical size.
2. **Literal Restriction, Lifting & Unit-Clause Combination:**
   - `restrictClause`, `restrictCNF`, `dagDer_restrict`, `restrictDagRef`.
   - `dagDer_addLit`: lifting a refutation of `φ|_{l=1}` to a derivation of `[negLit l]`
     from `φ` with width increase `≤ 1`.
   - `dagDer_of_unit_and_restrict`: combining a width-`W` derivation of `[negLit l]`
     with a width-`W` refutation of `φ|_{l=0}` into a width-`W` refutation of `φ`.
3. **Ben-Sasson–Wigderson (2001) Size–Width Trade-off for General DAG Resolution:**
   - `bsw_dag_size_width`: for any CNF `φ` on `n ≥ 1` variables of initial width `≤ w₀`
     and any `1 ≤ k ≤ 2 * n`, if `π : DagResRefutation φ` satisfies
     `π.size * (2 * n - k) ^ d < (2 * n) ^ d`, then `φ` admits a `DagResRefutation`
     of width `≤ max w₀ k + d`.
   - `bsw_dag_size_lower_bound`: contrapositive size lower bound
     `(2 * n) ^ d ≤ π.size * (2 * n - k) ^ d`.
   - `bsw_dag_exp_lower_bound`: explicit base-2 exponential lower bound
     `2 ^ q ≤ π.size` whenever `2 * n ≤ r * k` and refutation width exceeds
     `max w₀ k + q * r` (yielding `2 ^ Ω((W - w₀)² / n)`).
4. **Ben-Sasson–Wigderson Size–Width Trade-off for Tree-Like Resolution:**
   - `bsw_tree_size_width`: if `π : TreeResRefutation φ` has `π.leaves < 2 ^ d`,
     then `φ` admits a `DagResRefutation` of width `≤ w₀ + d`.
   - `bsw_tree_size_lower_bound`: if every `DagResRefutation φ` has width `> w₀ + d`,
     then every `TreeResRefutation φ` has `2 ^ d ≤ π.leaves`.

Pure core Lean 4 (no Mathlib imports), zero custom axioms.
-/

namespace Theory.Frontier.BSWWidthSize

open Core.Defs
open Theory.Ground.SAT
open Theory.Frontier.ResolutionPHP

/-! ## Section 1: Literal Negation, Deduplicated Clause Width & `cnfWidth` -/

/-- Flip the polarity of a literal. -/
def negLit (l : Literal) : Literal :=
  ⟨l.var, !l.neg⟩

theorem negLit_negLit (l : Literal) : negLit (negLit l) = l := by
  cases l with
  | mk v b => cases b <;> rfl

theorem negLit_ne (l : Literal) : negLit l ≠ l := by
  cases l with
  | mk v b => cases b <;> simp [negLit]

theorem negLit_var (l : Literal) : (negLit l).var = l.var := rfl

/-- Deduplicate a clause while preserving membership. -/
def dedupClause : Clause → Clause
  | [] => []
  | l :: ls => if l ∈ ls then dedupClause ls else l :: dedupClause ls

theorem mem_dedupClause {l : Literal} {c : Clause} : l ∈ dedupClause c ↔ l ∈ c := by
  induction c with
  | nil => simp [dedupClause]
  | cons x xs ih =>
    unfold dedupClause
    split
    · rename_i hmem
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact hmem
        · exact h
    · simp only [List.mem_cons, ih]

theorem dedupClause_nodup (c : Clause) : (dedupClause c).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold dedupClause
    split
    · exact ih
    · rename_i hnot
      rw [List.nodup_cons]
      exact ⟨fun h => hnot (mem_dedupClause.mp h), ih⟩

theorem dedupClause_length_le (c : Clause) : (dedupClause c).length ≤ c.length := by
  induction c with
  | nil => simp [dedupClause]
  | cons x xs ih =>
    unfold dedupClause
    split <;> simp only [List.length_cons] <;> omega

private theorem filter_ne_length_lt {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (hnd : xs.Nodup) (hx : x ∈ xs) :
    (xs.filter (fun y => decide (y ≠ x))).length < xs.length := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
      have hle := List.length_filter_le (fun y => !decide (y = x)) as
      omega
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hmem)
      have := ih hnd.2 hmem
      simp [hne]
      omega

private theorem nodup_filter {α : Type} {xs : List α} (p : α → Bool) (hnd : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases hp : p a
    · simp [hp]
      exact ih hnd.2
    · simp [hp]
      exact ⟨hnd.1, ih hnd.2⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hndX, hndY, hsub => by
    rw [List.nodup_cons] at hndX
    have hxY : x ∈ ys := hsub x List.mem_cons_self
    let ys' := ys.filter (fun y => decide (y ≠ x))
    have hndY' : ys'.Nodup := nodup_filter _ hndY
    have hlt : ys'.length < ys.length := filter_ne_length_lt hndY hxY
    have hsub' : ∀ a ∈ xs, a ∈ ys' := by
      intro a ha
      exact List.mem_filter.mpr ⟨hsub a (List.mem_cons_of_mem _ ha),
        decide_eq_true (fun heq => hndX.1 (heq ▸ ha))⟩
    have ih := nodup_length_le_of_subset xs ys' hndX.2 hndY' hsub'
    simp only [List.length_cons]
    omega
termination_by xs => xs.length

/-- The width of a clause is its number of distinct literals. -/
def clauseWidth (c : Clause) : Nat :=
  (dedupClause c).length

theorem clauseWidth_nil : clauseWidth [] = 0 := rfl

theorem clauseWidth_singleton (l : Literal) : clauseWidth [l] = 1 := rfl

theorem clauseWidth_le_length (c : Clause) : clauseWidth c ≤ c.length :=
  dedupClause_length_le c

theorem clauseWidth_subset {c₁ c₂ : Clause} (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    clauseWidth c₁ ≤ clauseWidth c₂ :=
  nodup_length_le_of_subset (dedupClause c₁) (dedupClause c₂)
    (dedupClause_nodup c₁) (dedupClause_nodup c₂)
    (fun l hl => mem_dedupClause.mpr (hsub l (mem_dedupClause.mp hl)))

theorem clauseWidth_cons_le (l : Literal) (c : Clause) :
    clauseWidth (l :: c) ≤ clauseWidth c + 1 := by
  change (if l ∈ c then dedupClause c else l :: dedupClause c).length ≤ (dedupClause c).length + 1
  split
  · omega
  · simp only [List.length_cons]; omega

/-- Maximum clause width over a list of clauses (`CNF` or derivation lines). -/
def cnfWidth (φ : List Clause) : Nat :=
  φ.foldl (fun acc c => max acc (clauseWidth c)) 0

private theorem foldl_max_init (φ : List Clause) (a : Nat) :
    φ.foldl (fun acc c => max acc (clauseWidth c)) a =
    max a (φ.foldl (fun acc c => max acc (clauseWidth c)) 0) := by
  induction φ generalizing a with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max a (clauseWidth c)), ih (clauseWidth c), Nat.max_assoc]

theorem cnfWidth_nil : cnfWidth [] = 0 := rfl

theorem cnfWidth_cons (c : Clause) (φ : List Clause) :
    cnfWidth (c :: φ) = max (clauseWidth c) (cnfWidth φ) := by
  unfold cnfWidth
  simp only [List.foldl_cons, Nat.zero_max]
  exact foldl_max_init φ (clauseWidth c)

theorem cnfWidth_append (φ₁ φ₂ : List Clause) :
    cnfWidth (φ₁ ++ φ₂) = max (cnfWidth φ₁) (cnfWidth φ₂) := by
  induction φ₁ with
  | nil => simp [cnfWidth_nil]
  | cons c cs ih =>
    simp only [List.cons_append, cnfWidth_cons, ih, Nat.max_assoc]

theorem clauseWidth_le_cnfWidth {c : Clause} {φ : List Clause} (hc : c ∈ φ) :
    clauseWidth c ≤ cnfWidth φ := by
  induction φ with
  | nil => cases hc
  | cons x xs ih =>
    rw [cnfWidth_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem cnfWidth_le_iff {φ : List Clause} {w : Nat} :
    cnfWidth φ ≤ w ↔ ∀ c ∈ φ, clauseWidth c ≤ w := by
  induction φ with
  | nil => simp [cnfWidth_nil]
  | cons x xs ih =>
    rw [cnfWidth_cons, Nat.max_le, ih]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact h1
      · exact h2 c hmem
    · intro h
      exact ⟨h x List.mem_cons_self, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

/-! ## Section 2: General (DAG-like) Resolution Proof System -/

/-- A single valid step deriving clause `c` from CNF `φ` and previously derived clauses `prev`:
- an axiom from `φ`,
- weakening of an earlier clause in `prev`, or
- binary resolution (with optional weakening) of two earlier clauses in `prev` on variable `v`. -/
def ValidStep (φ : CNF) (prev : List Clause) (c : Clause) : Prop :=
  c ∈ φ ∨
  (∃ c₁ ∈ prev, ∀ l ∈ c₁, l ∈ c) ∨
  (∃ v : Nat, ∃ c₁ ∈ prev, ∃ c₂ ∈ prev,
    (∀ l ∈ c₁, l = ⟨v, false⟩ ∨ l ∈ c) ∧
    (∀ l ∈ c₂, l = ⟨v, true⟩ ∨ l ∈ c))

private theorem validStep_mono_prev {φ : CNF} {prev₁ prev₂ : List Clause} {c : Clause}
    (hsub : ∀ x ∈ prev₁, x ∈ prev₂) (hs : ValidStep φ prev₁ c) :
    ValidStep φ prev₂ c := by
  rcases hs with hax | ⟨c₁, hc₁, hwk⟩ | ⟨v, c₁, hc₁, c₂, hc₂, h1, h2⟩
  · exact Or.inl hax
  · exact Or.inr (Or.inl ⟨c₁, hsub c₁ hc₁, hwk⟩)
  · exact Or.inr (Or.inr ⟨v, c₁, hsub c₁ hc₁, c₂, hsub c₂ hc₂, h1, h2⟩)

/-- A general (DAG-like) Resolution derivation from `φ`, stored in reverse chronological order
(the head is the latest derived clause, and the tail is the prefix of earlier clauses). -/
inductive DagDer (φ : CNF) : List Clause → Prop where
  | nil : DagDer φ []
  | cons {c : Clause} {π : List Clause} (hstep : ValidStep φ π c) (hrest : DagDer φ π) :
      DagDer φ (c :: π)

/-- A general (DAG-like) Resolution refutation of `φ` is a valid derivation containing `[]`. -/
structure DagResRefutation (φ : CNF) where
  lines : List Clause
  valid : DagDer φ lines
  refutes : [] ∈ lines

/-- Number of clauses (lines) in a DAG Resolution refutation. -/
def DagResRefutation.size {φ : CNF} (π : DagResRefutation φ) : Nat :=
  π.lines.length

/-- Width of a DAG Resolution refutation (maximum clause width across all lines). -/
def DagResRefutation.width {φ : CNF} (π : DagResRefutation φ) : Nat :=
  cnfWidth π.lines

theorem dagDer_append {φ : CNF} {π₁ π₂ : List Clause}
    (h₁ : DagDer φ π₁) (h₂ : DagDer φ π₂) :
    DagDer φ (π₂ ++ π₁) := by
  induction h₂ with
  | nil => exact h₁
  | cons hstep _ ih =>
    exact .cons (validStep_mono_prev (fun x hx => List.mem_append_left _ hx) hstep) ih

theorem dagDer_axioms (φ : CNF) : DagDer φ φ := by
  suffices ∀ ψ : CNF, (∀ c ∈ ψ, c ∈ φ) → DagDer φ ψ from this φ (fun _ h => h)
  intro ψ hsub
  induction ψ with
  | nil => exact .nil
  | cons c cs ih =>
    exact .cons (Or.inl (hsub c List.mem_cons_self))
      (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)))

theorem dagDer_from_derived {φ ψ : CNF} {π₁ π₂ : List Clause}
    (h₁ : DagDer φ π₁) (hψ : ∀ c ∈ ψ, c ∈ π₁) (h₂ : DagDer ψ π₂) :
    DagDer φ (π₂ ++ π₁) := by
  induction h₂ with
  | nil => exact h₁
  | cons hstep _ ih =>
    refine .cons ?_ ih
    rcases hstep with hax | ⟨c₁, hc₁, hwk⟩ | ⟨v, c₁, hc₁, c₂, hc₂, hs1, hs2⟩
    · exact Or.inr (Or.inl ⟨_, List.mem_append_right _ (hψ _ hax), fun _ hl => hl⟩)
    · exact Or.inr (Or.inl ⟨c₁, List.mem_append_left _ hc₁, hwk⟩)
    · exact Or.inr (Or.inr ⟨v, c₁, List.mem_append_left _ hc₁, c₂, List.mem_append_left _ hc₂, hs1, hs2⟩)

private theorem evalClause_true_iff (c : Clause) (a : Assignment) :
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

/-- Every clause in a DAG Resolution derivation from `φ` is semantically implied by `φ`. -/
theorem dagDer_sound {φ : CNF} {π : List Clause} (h : DagDer φ π)
    (a : Assignment) (hφ : evalCNF φ a = true) :
    ∀ c ∈ π, evalClause c a = true := by
  induction h with
  | nil => intro c hc; cases hc
  | cons hstep _ ih =>
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · rcases hstep with hax | ⟨c₁, hc₁, hwk⟩ | ⟨v, c₁, hc₁, c₂, hc₂, hs1, hs2⟩
      · exact (evalCNF_eq_true_iff φ a).mp hφ _ hax
      · obtain ⟨l, hl, hev⟩ := (evalClause_true_iff c₁ a).mp (ih c₁ hc₁)
        exact (evalClause_true_iff _ a).mpr ⟨l, hwk l hl, hev⟩
      · cases hav : a v with
        | false =>
          obtain ⟨l, hl, hev⟩ := (evalClause_true_iff c₁ a).mp (ih c₁ hc₁)
          rcases hs1 l hl with rfl | hmem'
          · simp [evalLit, hav] at hev
          · exact (evalClause_true_iff _ a).mpr ⟨l, hmem', hev⟩
        | true =>
          obtain ⟨l, hl, hev⟩ := (evalClause_true_iff c₂ a).mp (ih c₂ hc₂)
          rcases hs2 l hl with rfl | hmem'
          · simp [evalLit, hav] at hev
          · exact (evalClause_true_iff _ a).mpr ⟨l, hmem', hev⟩
    · exact ih c' hmem

/-- **Soundness of General (DAG) Resolution:** If `φ` has a DAG Resolution refutation,
then `φ` is unsatisfiable. -/
theorem dagRes_sound {φ : CNF} (π : DagResRefutation φ) : ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  have h := dagDer_sound π.valid a ha [] π.refutes
  simp [evalClause] at h

/-- Compile a tree-like Resolution derivation into a DAG Resolution derivation
with no increase in total size. -/
def treeResToLines {φ : CNF} {c : Clause} : TreeRes φ c → List Clause
  | .axiom_ c _ => [c]
  | .resolve _ _ _ c _ _ l r => c :: (treeResToLines l ++ treeResToLines r)

theorem treeResToLines_mem {φ : CNF} {c : Clause} (π : TreeRes φ c) :
    c ∈ treeResToLines π := by
  cases π <;> simp [treeResToLines]

theorem treeResToLines_length {φ : CNF} {c : Clause} (π : TreeRes φ c) :
    (treeResToLines π).length = π.size := by
  induction π with
  | axiom_ _ _ => rfl
  | resolve _ _ _ _ _ _ _ _ ihL ihR =>
    simp only [treeResToLines, TreeRes.size, List.length_cons, List.length_append, ihL, ihR]
    omega

theorem treeResToLines_valid {φ : CNF} {c : Clause} (π : TreeRes φ c) :
    DagDer φ (treeResToLines π) := by
  induction π with
  | axiom_ c hc =>
    exact .cons (Or.inl hc) .nil
  | resolve v c₁ c₂ c hsub₁ hsub₂ l r ihL ihR =>
    exact .cons
      (Or.inr (Or.inr ⟨v, c₁, List.mem_append_left _ (treeResToLines_mem l),
        c₂, List.mem_append_right _ (treeResToLines_mem r), hsub₁, hsub₂⟩))
      (dagDer_append ihR ihL)

/-- Every `TreeResRefutation φ` embeds into `DagResRefutation φ` with identical size. -/
def treeRes_to_dagRes {φ : CNF} (π : TreeResRefutation φ) : DagResRefutation φ where
  lines := treeResToLines π
  valid := treeResToLines_valid π
  refutes := treeResToLines_mem π

theorem treeRes_to_dagRes_size {φ : CNF} (π : TreeResRefutation φ) :
    (treeRes_to_dagRes π).size = π.size :=
  treeResToLines_length π

/-- Concrete DAG Resolution refutation of `phpCNF 1` (size 5, width 2). -/
def php1_dag_refutation : DagResRefutation (phpCNF 1) :=
  treeRes_to_dagRes php1_refutation

/-! ## Section 3: Literal Restriction, Lifting & Unit-Clause Combination -/

/-- Restrict clause `c` by setting literal `l = true`:
- if `l ∈ c`, the clause is satisfied and dropped (`none`);
- otherwise `negLit l` is removed from `c`. -/
def restrictClause (l : Literal) (c : Clause) : Option Clause :=
  if l ∈ c then none else some (c.filter (fun l' => decide (l' ≠ negLit l)))

/-- Restrict a CNF or list of clauses by setting literal `l = true`. -/
def restrictCNF (l : Literal) (φ : List Clause) : List Clause :=
  φ.filterMap (restrictClause l)

theorem restrictClause_nil (l : Literal) : restrictClause l [] = some [] := rfl

theorem restrictClause_subset {l : Literal} {c c' : Clause}
    (h : restrictClause l c = some c') :
    ∀ x ∈ c', x ∈ c ∧ x ≠ negLit l ∧ x ≠ l := by
  unfold restrictClause at h
  split at h
  · cases h
  · rename_i hnot
    injection h with heq
    subst heq
    intro x hx
    have hf := List.mem_filter.mp hx
    refine ⟨hf.1, of_decide_eq_true hf.2, fun hxl => hnot (hxl ▸ hf.1)⟩

theorem restrictClause_var_ne {l : Literal} {c c' : Clause}
    (h : restrictClause l c = some c') {x : Literal} (hx : x ∈ c') :
    x.var ≠ l.var := by
  have ⟨_, hne1, hne2⟩ := restrictClause_subset h x hx
  intro hveq
  cases x with
  | mk vx bx =>
    cases l with
    | mk vl bl =>
      dsimp only at hveq
      subst hveq
      cases bx <;> cases bl <;> simp [negLit] at hne1 hne2

theorem restrictClause_width_le {l : Literal} {c c' : Clause}
    (h : restrictClause l c = some c') :
    clauseWidth c' ≤ clauseWidth c :=
  clauseWidth_subset (fun x hx => (restrictClause_subset h x hx).1)

theorem restrictCNF_width_le (l : Literal) (φ : List Clause) :
    cnfWidth (restrictCNF l φ) ≤ cnfWidth φ := by
  rw [cnfWidth_le_iff]
  intro c' hc'
  rcases List.mem_filterMap.mp hc' with ⟨c, hc, hrc⟩
  exact Nat.le_trans (restrictClause_width_le hrc) (clauseWidth_le_cnfWidth hc)

theorem restrictClause_eq_self {l : Literal} {c : Clause}
    (hno : ∀ x ∈ c, x.var ≠ l.var) :
    restrictClause l c = some c := by
  unfold restrictClause
  have hnot : l ∉ c := fun h => hno l h rfl
  simp only [hnot, ↓reduceIte]
  exact congrArg some (List.filter_eq_self.mpr (fun x hx =>
    decide_eq_true (fun heq => hno x hx (by rw [heq]; rfl))))

theorem restrictCNF_eq_self {l : Literal} {φ : CNF}
    (hno : ∀ c ∈ φ, ∀ x ∈ c, x.var ≠ l.var) :
    restrictCNF l φ = φ := by
  unfold restrictCNF
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filterMap_cons, restrictClause_eq_self (hno c List.mem_cons_self)]
    congr 1
    exact ih (fun c' hc' => hno c' (List.mem_cons_of_mem _ hc'))

/-- Restricting a valid DAG derivation by `l = true` yields a valid DAG derivation
from `restrictCNF l φ`. -/
theorem dagDer_restrict (l : Literal) {φ : CNF} {π : List Clause} (h : DagDer φ π) :
    DagDer (restrictCNF l φ) (restrictCNF l π) := by
  induction h with
  | nil => exact .nil
  | @cons c prev hstep _ ih =>
    unfold restrictCNF
    simp only [List.filterMap_cons]
    cases hrc : restrictClause l c with
    | none => exact ih
    | some c' =>
      refine .cons ?_ ih
      have hl_not_c : l ∉ c := by
        unfold restrictClause at hrc
        split at hrc
        · cases hrc
        · assumption
      have hc'_eq : c' = c.filter (fun x => decide (x ≠ negLit l)) := by
        unfold restrictClause at hrc
        simp only [hl_not_c, ↓reduceIte, Option.some.injEq] at hrc
        exact hrc.symm
      rcases hstep with hax | ⟨c₁, hc₁, hwk⟩ | ⟨v, c₁, hc₁, c₂, hc₂, hs1, hs2⟩
      · exact Or.inl (List.mem_filterMap.mpr ⟨c, hax, hrc⟩)
      · have hl_not_c₁ : l ∉ c₁ := fun h => hl_not_c (hwk l h)
        let c₁' := c₁.filter (fun x => decide (x ≠ negLit l))
        have hrc₁ : restrictClause l c₁ = some c₁' := by
          unfold restrictClause; simp [hl_not_c₁, c₁']
        refine Or.inr (Or.inl ⟨c₁', List.mem_filterMap.mpr ⟨c₁, hc₁, hrc₁⟩, ?_⟩)
        intro x hx
        have hf := List.mem_filter.mp hx
        rw [hc'_eq]
        exact List.mem_filter.mpr ⟨hwk x hf.1, hf.2⟩
      · by_cases hv : v = l.var
        · cases hlneg : l.neg with
          | false =>
            have hl_eq : l = ⟨v, false⟩ := by cases l; simp_all
            have hnl_eq : negLit l = ⟨v, true⟩ := by rw [hl_eq]; rfl
            have hl_not_c₂ : l ∉ c₂ := by
              intro hmem
              rcases hs2 l hmem with h | h
              · rw [hl_eq] at h; cases h
              · exact hl_not_c h
            let c₂' := c₂.filter (fun x => decide (x ≠ negLit l))
            have hrc₂ : restrictClause l c₂ = some c₂' := by
              unfold restrictClause; simp [hl_not_c₂, c₂']
            refine Or.inr (Or.inl ⟨c₂', List.mem_filterMap.mpr ⟨c₂, hc₂, hrc₂⟩, ?_⟩)
            intro x hx
            have hf := List.mem_filter.mp hx
            have hne : x ≠ ⟨v, true⟩ := hnl_eq ▸ of_decide_eq_true hf.2
            rcases hs2 x hf.1 with heq | hxc
            · exact absurd heq hne
            · rw [hc'_eq]; exact List.mem_filter.mpr ⟨hxc, hf.2⟩
          | true =>
            have hl_eq : l = ⟨v, true⟩ := by cases l; simp_all
            have hnl_eq : negLit l = ⟨v, false⟩ := by rw [hl_eq]; rfl
            have hl_not_c₁ : l ∉ c₁ := by
              intro hmem
              rcases hs1 l hmem with h | h
              · rw [hl_eq] at h; cases h
              · exact hl_not_c h
            let c₁' := c₁.filter (fun x => decide (x ≠ negLit l))
            have hrc₁ : restrictClause l c₁ = some c₁' := by
              unfold restrictClause; simp [hl_not_c₁, c₁']
            refine Or.inr (Or.inl ⟨c₁', List.mem_filterMap.mpr ⟨c₁, hc₁, hrc₁⟩, ?_⟩)
            intro x hx
            have hf := List.mem_filter.mp hx
            have hne : x ≠ ⟨v, false⟩ := hnl_eq ▸ of_decide_eq_true hf.2
            rcases hs1 x hf.1 with heq | hxc
            · exact absurd heq hne
            · rw [hc'_eq]; exact List.mem_filter.mpr ⟨hxc, hf.2⟩
        · have hl_ne_f : l ≠ ⟨v, false⟩ := fun h => hv (by rw [h])
          have hl_ne_t : l ≠ ⟨v, true⟩ := fun h => hv (by rw [h])
          have hl_not_c₁ : l ∉ c₁ := fun hmem =>
            (hs1 l hmem).elim hl_ne_f hl_not_c
          have hl_not_c₂ : l ∉ c₂ := fun hmem =>
            (hs2 l hmem).elim hl_ne_t hl_not_c
          let c₁' := c₁.filter (fun x => decide (x ≠ negLit l))
          let c₂' := c₂.filter (fun x => decide (x ≠ negLit l))
          have hrc₁ : restrictClause l c₁ = some c₁' := by
            unfold restrictClause; simp [hl_not_c₁, c₁']
          have hrc₂ : restrictClause l c₂ = some c₂' := by
            unfold restrictClause; simp [hl_not_c₂, c₂']
          refine Or.inr (Or.inr ⟨v, c₁', List.mem_filterMap.mpr ⟨c₁, hc₁, hrc₁⟩,
            c₂', List.mem_filterMap.mpr ⟨c₂, hc₂, hrc₂⟩, ?_, ?_⟩)
          · intro x hx
            have hf := List.mem_filter.mp hx
            rcases hs1 x hf.1 with heq | hxc
            · exact Or.inl heq
            · rw [hc'_eq]; exact Or.inr (List.mem_filter.mpr ⟨hxc, hf.2⟩)
          · intro x hx
            have hf := List.mem_filter.mp hx
            rcases hs2 x hf.1 with heq | hxc
            · exact Or.inl heq
            · rw [hc'_eq]; exact Or.inr (List.mem_filter.mpr ⟨hxc, hf.2⟩)

/-- Restrict a DAG refutation of `φ` by setting `l = true`. -/
def restrictDagRef (l : Literal) {φ : CNF} (π : DagResRefutation φ) :
    DagResRefutation (restrictCNF l φ) where
  lines := restrictCNF l π.lines
  valid := dagDer_restrict l π.valid
  refutes := List.mem_filterMap.mpr ⟨[], π.refutes, restrictClause_nil l⟩

/-- Lift a DAG derivation from `restrictCNF l φ` back to `φ` by prepending `negLit l`
to every derived clause (increasing width by at most 1). -/
def addLitLines (l : Literal) (π : List Clause) : List Clause :=
  π.map (fun c => l :: c)

theorem cnfWidth_addLitLines (l : Literal) (π : List Clause) :
    cnfWidth (addLitLines l π) ≤ cnfWidth π + 1 := by
  rw [cnfWidth_le_iff]
  intro c hc
  rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
  have h1 := clauseWidth_cons_le l c₀
  have h2 := clauseWidth_le_cnfWidth hc₀
  omega

theorem dagDer_addLit (l : Literal) {φ : CNF} {π : List Clause}
    (h : DagDer (restrictCNF l φ) π) :
    DagDer φ (addLitLines (negLit l) π ++ φ) := by
  induction h with
  | nil => exact dagDer_axioms φ
  | @cons c prev hstep _ ih =>
    simp only [addLitLines, List.map_cons, List.cons_append]
    refine .cons ?_ ih
    rcases hstep with hax | ⟨c₁, hc₁, hwk⟩ | ⟨v, c₁, hc₁, c₂, hc₂, hs1, hs2⟩
    · rcases List.mem_filterMap.mp hax with ⟨c₀, hc₀, hrc⟩
      refine Or.inr (Or.inl ⟨c₀, List.mem_append_right _ hc₀, ?_⟩)
      unfold restrictClause at hrc
      split at hrc
      · cases hrc
      · injection hrc with heq
        intro x hx
        by_cases hxn : x = negLit l
        · exact hxn ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (heq ▸ List.mem_filter.mpr ⟨hx, decide_eq_true hxn⟩)
    · refine Or.inr (Or.inl ⟨negLit l :: c₁,
        List.mem_append_left _ (List.mem_map.mpr ⟨c₁, hc₁, rfl⟩), ?_⟩)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hwk x hmem)
    · refine Or.inr (Or.inr ⟨v, negLit l :: c₁,
        List.mem_append_left _ (List.mem_map.mpr ⟨c₁, hc₁, rfl⟩),
        negLit l :: c₂,
        List.mem_append_left _ (List.mem_map.mpr ⟨c₂, hc₂, rfl⟩), ?_, ?_⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · rcases hs1 x hmem with heq | hxc
          · exact Or.inl heq
          · exact Or.inr (List.mem_cons_of_mem _ hxc)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Or.inr List.mem_cons_self
        · rcases hs2 x hmem with heq | hxc
          · exact Or.inl heq
          · exact Or.inr (List.mem_cons_of_mem _ hxc)

/-- Combine a width-`W` derivation of the unit clause `[negLit l]` from `φ` with a
width-`W` refutation of `restrictCNF (negLit l) φ` to produce a width-`W` refutation of `φ`. -/
theorem dagDer_of_unit_and_restrict (l : Literal) {φ : CNF} {W : Nat}
    (hφW : cnfWidth φ ≤ W)
    {σ₁ : List Clause} (hσ₁ : DagDer φ σ₁) (hunit : [negLit l] ∈ σ₁) (hW₁ : cnfWidth σ₁ ≤ W)
    (ρ₀ : DagResRefutation (restrictCNF (negLit l) φ)) (hW₀ : ρ₀.width ≤ W) :
    ∃ ρ : DagResRefutation φ, ρ.width ≤ W := by
  let base := φ ++ σ₁
  have hbase : DagDer φ base := dagDer_append hσ₁ (dagDer_axioms φ)
  have hbaseW : cnfWidth base ≤ W := by
    rw [cnfWidth_append]; exact Nat.max_le.mpr ⟨hφW, hW₁⟩
  have hmid : DagDer φ (restrictCNF (negLit l) φ ++ base) := by
    suffices ∀ ψ : List Clause, (∀ c' ∈ ψ, c' ∈ restrictCNF (negLit l) φ) →
        DagDer φ (ψ ++ base) from this _ (fun _ h => h)
    intro ψ hsub
    induction ψ with
    | nil => exact hbase
    | cons c' cs ih =>
      refine .cons ?_ (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)))
      rcases List.mem_filterMap.mp (hsub c' List.mem_cons_self) with ⟨c, hc, hrc⟩
      unfold restrictClause at hrc
      split at hrc
      · cases hrc
      · injection hrc with heq
        have hc_in : c ∈ cs ++ base :=
          List.mem_append_right _ (List.mem_append_left _ hc)
        have hu_in : [negLit l] ∈ cs ++ base :=
          List.mem_append_right _ (List.mem_append_right _ hunit)
        have hsub_c : ∀ x ∈ c, x = l ∨ x ∈ c' := by
          intro x hx
          by_cases hxl : x = l
          · exact Or.inl hxl
          · right
            rw [← heq]
            refine List.mem_filter.mpr ⟨hx, decide_eq_true ?_⟩
            rw [negLit_negLit]; exact hxl
        cases hlneg : l.neg with
        | false =>
          have hl_eq : l = ⟨l.var, false⟩ := by cases l; simp_all
          have hnl_eq : negLit l = ⟨l.var, true⟩ := by rw [hl_eq]; rfl
          refine Or.inr (Or.inr ⟨l.var, c, hc_in, [negLit l], hu_in, ?_, ?_⟩)
          · intro x hx; rw [← hl_eq]; exact hsub_c x hx
          · intro x hx
            simp only [List.mem_singleton] at hx
            exact Or.inl (hx.trans hnl_eq)
        | true =>
          have hl_eq : l = ⟨l.var, true⟩ := by cases l; simp_all
          have hnl_eq : negLit l = ⟨l.var, false⟩ := by rw [hl_eq]; rfl
          refine Or.inr (Or.inr ⟨l.var, [negLit l], hu_in, c, hc_in, ?_, ?_⟩)
          · intro x hx
            simp only [List.mem_singleton] at hx
            exact Or.inl (hx.trans hnl_eq)
          · intro x hx; rw [← hl_eq]; exact hsub_c x hx
  let full := ρ₀.lines ++ (restrictCNF (negLit l) φ ++ base)
  have hfull : DagDer φ full :=
    dagDer_from_derived hmid (fun c' hc' => List.mem_append_left _ hc') ρ₀.valid
  have hfullW : cnfWidth full ≤ W := by
    rw [cnfWidth_append, cnfWidth_append]
    refine Nat.max_le.mpr ⟨hW₀, Nat.max_le.mpr ⟨?_, hbaseW⟩⟩
    exact Nat.le_trans (restrictCNF_width_le (negLit l) φ) hφW
  exact ⟨⟨full, hfull, List.mem_append_left _ ρ₀.refutes⟩, hfullW⟩

/-! ## Section 4: Heavy Literal Double-Counting & Variable Projection -/

/-- All positive and negative literals over a variable list `V`. -/
def allLits (V : List Nat) : List Literal :=
  V.flatMap (fun v => [⟨v, false⟩, ⟨v, true⟩])

theorem allLits_length (V : List Nat) : (allLits V).length = 2 * V.length := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    unfold allLits at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem mem_allLits {V : List Nat} {l : Literal} : l ∈ allLits V ↔ l.var ∈ V := by
  unfold allLits
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact hv
  · intro hv
    refine ⟨l.var, hv, ?_⟩
    cases l with
    | mk v b => cases b <;> simp

theorem allLits_nodup {V : List Nat} (hnd : V.Nodup) : (allLits V).Nodup := by
  induction V with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    unfold allLits
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ih hnd.2⟩
    · intro h
      rcases List.mem_cons.mp h with heq | hmem
      · cases heq
      · exact hnd.1 (mem_allLits.mp hmem)
    · intro hmem
      exact hnd.1 (mem_allLits.mp hmem)

/-- Clauses in `π` with width strictly greater than `k` ("fat" clauses). -/
def fatClauses (k : Nat) (π : List Clause) : List Clause :=
  π.filter (fun c => decide (k < clauseWidth c))

/-- Number of clauses in `F` containing literal `l`. -/
def litFreq (F : List Clause) (l : Literal) : Nat :=
  (F.filter (fun c => decide (l ∈ c))).length

private theorem sumList_add_init {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

private theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    (x :: xs).foldl (fun acc y => acc + f y) 0 = f x + xs.foldl (fun acc y => acc + f y) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  exact sumList_add_init xs f (f x)

private theorem sumList_add {α : Type} (xs : List α) (f g : α → Nat) :
    xs.foldl (fun acc x => acc + (f x + g x)) 0 =
    xs.foldl (fun acc x => acc + f x) 0 + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    omega

private theorem sumList_indicator {α : Type} (xs : List α) (p : α → Bool) :
    xs.foldl (fun acc x => acc + if p x then 1 else 0) 0 = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumList_cons, ih]
    cases hp : p x <;> simp [hp] <;> omega

private theorem exists_mem_mul_ge_sum {α : Type} (xs : List α) (f : α → Nat) (hne : xs ≠ []) :
    ∃ x ∈ xs, xs.foldl (fun acc y => acc + f y) 0 ≤ xs.length * f x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      simp
    | cons b bs =>
      obtain ⟨y, hy, hge⟩ := ih (by simp)
      rw [sumList_cons]
      simp only [List.length_cons] at hge ⊢
      by_cases hcmp : f a ≥ f y
      · refine ⟨a, List.mem_cons_self, ?_⟩
        have hmul : (bs.length + 1) * f y ≤ (bs.length + 1) * f a := Nat.mul_le_mul_left _ hcmp
        have hsucc : (bs.length + 1 + 1) * f a = (bs.length + 1) * f a + f a := Nat.succ_mul _ _
        omega
      · refine ⟨y, List.mem_cons_of_mem _ hy, ?_⟩
        have hsucc : (bs.length + 1 + 1) * f y = (bs.length + 1) * f y + f y := Nat.succ_mul _ _
        omega

/-- Double-counting bound: the sum of literal frequencies over `allLits V` is at least
`F.length * (k + 1)` when every clause in `F` has width `> k` and variables in `V`. -/
private theorem sum_litFreq_ge (V : List Nat) (hnd : V.Nodup) (k : Nat) (F : List Clause)
    (hfat : ∀ c ∈ F, k < clauseWidth c)
    (hvars : ∀ c ∈ F, ∀ l ∈ c, l.var ∈ V) :
    F.length * (k + 1) ≤ (allLits V).foldl (fun acc l => acc + litFreq F l) 0 := by
  induction F with
  | nil => simp
  | cons c cs ih =>
    have hsplit : ∀ l : Literal,
        litFreq (c :: cs) l = (if decide (l ∈ c) then 1 else 0) + litFreq cs l := by
      intro l
      unfold litFreq
      cases h : decide (l ∈ c) <;> simp [h] <;> omega
    have hcongr :
        (allLits V).foldl (fun acc l => acc + litFreq (c :: cs) l) 0 =
        (allLits V).foldl (fun acc l => acc + ((if decide (l ∈ c) then 1 else 0) + litFreq cs l)) 0 := by
      congr 1; funext acc l; rw [hsplit l]
    rw [hcongr, sumList_add, sumList_indicator]
    have hc_fat : k + 1 ≤ clauseWidth c := hfat c List.mem_cons_self
    have hc_sub : clauseWidth c ≤ ((allLits V).filter (fun l => decide (l ∈ c))).length := by
      apply nodup_length_le_of_subset (dedupClause c) _ (dedupClause_nodup c)
        (nodup_filter _ (allLits_nodup hnd))
      intro l hl
      have hlc : l ∈ c := mem_dedupClause.mp hl
      exact List.mem_filter.mpr ⟨mem_allLits.mpr (hvars c List.mem_cons_self l hlc),
        decide_eq_true hlc⟩
    have hih := ih (fun x hx => hfat x (List.mem_cons_of_mem _ hx))
      (fun x hx => hvars x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]
    have hmul : (cs.length + 1) * (k + 1) = cs.length * (k + 1) + (k + 1) := Nat.succ_mul _ _
    omega

/-- **Heavy Literal Lemma:** If `F` is a non-empty list of clauses of width `> k` over
variables `V`, then some literal `l` over `V` appears in at least `F.length * k / (2 * V.length)`
clauses of `F`. -/
private theorem exists_heavy_literal (V : List Nat) (hnd : V.Nodup) (k : Nat) (F : List Clause)
    (hFne : F ≠ [])
    (hfat : ∀ c ∈ F, k < clauseWidth c)
    (hvars : ∀ c ∈ F, ∀ l ∈ c, l.var ∈ V) :
    ∃ l ∈ allLits V, F.length * k ≤ 2 * V.length * litFreq F l := by
  have hVne : allLits V ≠ [] := by
    cases F with
    | nil => exact absurd rfl hFne
    | cons c cs =>
      have hpos : 0 < (dedupClause c).length := Nat.lt_of_le_of_lt (Nat.zero_le k) (hfat c List.mem_cons_self)
      cases hdc : dedupClause c with
      | nil => simp [hdc] at hpos
      | cons l ls =>
        have hlc : l ∈ c := mem_dedupClause.mp (hdc ▸ List.mem_cons_self)
        have hlin : l ∈ allLits V := mem_allLits.mpr (hvars c List.mem_cons_self l hlc)
        intro hemp; rw [hemp] at hlin; cases hlin
  obtain ⟨l, hl, hmax⟩ := exists_mem_mul_ge_sum (allLits V) (litFreq F) hVne
  have hsum := sum_litFreq_ge V hnd k F hfat hvars
  rw [allLits_length] at hmax
  refine ⟨l, hl, ?_⟩
  have hle : F.length * k ≤ F.length * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
  omega

/-- Restricting by `l` eliminates every fat clause containing `l` and never creates new fat clauses. -/
private theorem fatClauses_restrict_length_le (k : Nat) (l : Literal) (π : List Clause) :
    (fatClauses k (restrictCNF l π)).length + litFreq (fatClauses k π) l ≤
    (fatClauses k π).length := by
  unfold fatClauses litFreq restrictCNF
  induction π with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filterMap_cons]
    cases hrc : restrictClause l c with
    | none =>
      have hlc : l ∈ c := by
        unfold restrictClause at hrc
        split at hrc
        · assumption
        · cases hrc
      by_cases hfat : k < clauseWidth c
      · simp [-List.filter_filter, hfat, hlc]
        omega
      · simp [-List.filter_filter, hfat]
        exact ih
    | some c' =>
      have hlc : l ∉ c := by
        unfold restrictClause at hrc
        split at hrc
        · cases hrc
        · assumption
      have hw : clauseWidth c' ≤ clauseWidth c := restrictClause_width_le hrc
      by_cases hfat : k < clauseWidth c
      · by_cases hfat' : k < clauseWidth c'
        · simp [-List.filter_filter, hfat, hfat', hlc]
          omega
        · simp [-List.filter_filter, hfat, hfat', hlc]
          omega
      · have hfat' : ¬ (k < clauseWidth c') := by omega
        simp [-List.filter_filter, hfat, hfat']
        exact ih

private theorem fatClauses_restrict_le_self (k : Nat) (l : Literal) (π : List Clause) :
    (fatClauses k (restrictCNF l π)).length ≤ (fatClauses k π).length := by
  have := fatClauses_restrict_length_le k l π
  omega

/-- Extract all variables `≥ n` appearing in a list of clauses. -/
private def extraVars (n : Nat) (π : List Clause) : List Nat :=
  (π.flatMap (fun c => c.map (fun l => l.var))).filter (fun v => decide (n ≤ v))

private theorem extraVars_spec (n : Nat) (π : List Clause) {c : Clause} (hc : c ∈ π)
    {l : Literal} (hl : l ∈ c) (hge : n ≤ l.var) :
    l.var ∈ extraVars n π := by
  unfold extraVars
  refine List.mem_filter.mpr ⟨?_, decide_eq_true hge⟩
  exact List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩

private theorem restrict_extraVars_list (n : Nat) {φ : CNF}
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.var < n) :
    ∀ (vs : List Nat) (π : DagResRefutation φ),
      (∀ v ∈ vs, n ≤ v) →
      (∀ c ∈ π.lines, ∀ l ∈ c, l.var < n ∨ l.var ∈ vs) →
      ∃ π' : DagResRefutation φ,
        π'.size ≤ π.size ∧ (∀ c ∈ π'.lines, ∀ l ∈ c, l.var < n)
  | [], π, _, hbound =>
    ⟨π, Nat.le_refl _, fun c hc l hl => (hbound c hc l hl).elim id (fun h => by cases h)⟩
  | v :: vs, π, hvge, hbound => by
    have hv_ge_n : n ≤ v := hvge v List.mem_cons_self
    let l : Literal := ⟨v, true⟩
    have hφ_eq : restrictCNF l φ = φ :=
      restrictCNF_eq_self (fun c hc x hx => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hφ c hc x hx) hv_ge_n))
    have hvalid₁ : DagDer φ (restrictCNF l π.lines) :=
      Eq.mp (congrArg (fun ψ => DagDer ψ (restrictCNF l π.lines)) hφ_eq)
        (dagDer_restrict l π.valid)
    let π₁ : DagResRefutation φ :=
      ⟨restrictCNF l π.lines, hvalid₁,
        List.mem_filterMap.mpr ⟨[], π.refutes, restrictClause_nil l⟩⟩
    have hlines : π₁.lines = restrictCNF l π.lines := rfl
    have hsz : π₁.size ≤ π.size := by
      unfold DagResRefutation.size
      rw [hlines]
      unfold restrictCNF
      exact List.length_filterMap_le _ _
    have hbound₁ : ∀ c ∈ π₁.lines, ∀ x ∈ c, x.var < n ∨ x.var ∈ vs := by
      intro c hc x hx
      rw [hlines] at hc
      rcases List.mem_filterMap.mp hc with ⟨c₀, hc₀, hrc⟩
      have hx₀ : x ∈ c₀ := (restrictClause_subset hrc x hx).1
      have hne : x.var ≠ v := restrictClause_var_ne hrc hx
      rcases hbound c₀ hc₀ x hx₀ with hlt | hmem
      · exact Or.inl hlt
      · rcases List.mem_cons.mp hmem with heq | htail
        · exact absurd heq hne
        · exact Or.inr htail
    obtain ⟨π', hsz', hb'⟩ :=
      restrict_extraVars_list n hφ vs π₁ (fun u hu => hvge u (List.mem_cons_of_mem _ hu)) hbound₁
    exact ⟨π', Nat.le_trans hsz' hsz, hb'⟩

/-- Eliminate any auxiliary variables `≥ n` from a DAG refutation of `φ` without
increasing refutation size. -/
theorem project_dagRes_vars (n : Nat) {φ : CNF}
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.var < n) (π : DagResRefutation φ) :
    ∃ π' : DagResRefutation φ,
      π'.size ≤ π.size ∧ (∀ c ∈ π'.lines, ∀ l ∈ c, l.var < n) :=
  restrict_extraVars_list n hφ (extraVars n π.lines) π
    (fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2)
    (fun c hc l hl => by
      by_cases hlt : l.var < n
      · exact Or.inl hlt
      · exact Or.inr (extraVars_spec n π.lines hc hl (by omega)))

/-! ## Section 5: Ben-Sasson–Wigderson (2001) Size–Width Trade-off (General DAG Resolution) -/

/-- Core induction of the Ben-Sasson–Wigderson (2001) size–width trade-off for general
DAG-like Resolution, by structural induction on the number of active variables `m`. -/
private theorem bsw_dag_aux (N k w₀ : Nat) (hN : 1 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ 2 * N) :
    ∀ (m : Nat) (V : List Nat) (d : Nat) (φ : CNF) (π : DagResRefutation φ),
      V.Nodup → V.length ≤ m → V.length ≤ N →
      cnfWidth φ ≤ w₀ →
      (∀ c ∈ π.lines, ∀ l ∈ c, l.var ∈ V) →
      (fatClauses k π.lines).length * (2 * N - k) ^ d < (2 * N) ^ d →
      ∃ ρ : DagResRefutation φ, ρ.width ≤ max w₀ k + d
  | m, V, d, φ, π, hVnd, hVm, hVN, hφW, hvars, hbound => by
    by_cases hfat0 : (fatClauses k π.lines).length = 0
    · refine ⟨π, ?_⟩
      unfold DagResRefutation.width
      rw [cnfWidth_le_iff]
      intro c hc
      by_cases hgt : k < clauseWidth c
      · exfalso
        have hmem : c ∈ fatClauses k π.lines :=
          List.mem_filter.mpr ⟨hc, decide_eq_true hgt⟩
        have hpos : 0 < (fatClauses k π.lines).length := List.length_pos_of_mem hmem
        omega
      · omega
    · cases d with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one] at hbound
        omega
      | succ d' =>
        have hFne : fatClauses k π.lines ≠ [] := fun h => hfat0 (by simp [h])
        have hfat_spec : ∀ c ∈ fatClauses k π.lines, k < clauseWidth c :=
          fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2
        have hfat_vars : ∀ c ∈ fatClauses k π.lines, ∀ l ∈ c, l.var ∈ V :=
          fun c hc => hvars c (List.mem_filter.mp hc).1
        obtain ⟨l, hl_in, hheavy⟩ :=
          exists_heavy_literal V hVnd k (fatClauses k π.lines) hFne hfat_spec hfat_vars
        have hlv : l.var ∈ V := mem_allLits.mp hl_in
        cases m with
        | zero =>
          have : V.length = 0 := Nat.le_zero.mp hVm
          have : 0 < V.length := List.length_pos_of_mem hlv
          omega
        | succ m' =>
          let V' := V.filter (fun v => decide (v ≠ l.var))
          have hV'nd : V'.Nodup := nodup_filter _ hVnd
          have hV'lt : V'.length < V.length := filter_ne_length_lt hVnd hlv
          have hV'm : V'.length ≤ m' := by omega
          have hV'N : V'.length ≤ N := by omega
          -- Branch 1: restrict by `l = true`, reducing `d' + 1` to `d'`
          let π₁ := restrictDagRef l π
          have hvars₁ : ∀ c ∈ π₁.lines, ∀ x ∈ c, x.var ∈ V' := by
            intro c hc x hx
            rcases List.mem_filterMap.mp hc with ⟨c₀, hc₀, hrc⟩
            exact List.mem_filter.mpr
              ⟨hvars c₀ hc₀ x (restrictClause_subset hrc x hx).1,
               decide_eq_true (restrictClause_var_ne hrc hx)⟩
          have hbound₁ : (fatClauses k π₁.lines).length * (2 * N - k) ^ d' < (2 * N) ^ d' := by
            have hshrink := fatClauses_restrict_length_le k l π.lines
            have hheavyN : (fatClauses k π.lines).length * k ≤
                2 * N * litFreq (fatClauses k π.lines) l := by
              have hle : 2 * V.length * litFreq (fatClauses k π.lines) l ≤
                  2 * N * litFreq (fatClauses k π.lines) l :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have hstep : 2 * N * (fatClauses k π₁.lines).length ≤
                (fatClauses k π.lines).length * (2 * N - k) := by
              have h1 : 2 * N * (fatClauses k π₁.lines).length +
                  2 * N * litFreq (fatClauses k π.lines) l ≤
                  2 * N * (fatClauses k π.lines).length := by
                rw [← Nat.mul_add]
                exact Nat.mul_le_mul_left _ hshrink
              have h2 : (fatClauses k π.lines).length * (2 * N - k) +
                  (fatClauses k π.lines).length * k =
                  (fatClauses k π.lines).length * (2 * N) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hkN]
              have h3 : (fatClauses k π.lines).length * (2 * N) =
                  2 * N * (fatClauses k π.lines).length := Nat.mul_comm _ _
              omega
            have hmul : 2 * N * ((fatClauses k π₁.lines).length * (2 * N - k) ^ d') <
                2 * N * (2 * N) ^ d' := by
              have hA : 2 * N * ((fatClauses k π₁.lines).length * (2 * N - k) ^ d') =
                  (2 * N * (fatClauses k π₁.lines).length) * (2 * N - k) ^ d' := by
                rw [← Nat.mul_assoc]
              have hB : (fatClauses k π.lines).length * (2 * N - k) * (2 * N - k) ^ d' =
                  (fatClauses k π.lines).length * (2 * N - k) ^ (d' + 1) := by
                rw [Nat.mul_assoc, ← Nat.pow_succ']
              have hC : 2 * N * (2 * N) ^ d' = (2 * N) ^ (d' + 1) := by
                rw [Nat.pow_succ']
              rw [hA, hC]
              calc (2 * N * (fatClauses k π₁.lines).length) * (2 * N - k) ^ d'
                  ≤ (fatClauses k π.lines).length * (2 * N - k) * (2 * N - k) ^ d' :=
                    Nat.mul_le_mul_right _ hstep
                _ = (fatClauses k π.lines).length * (2 * N - k) ^ (d' + 1) := hB
                _ < (2 * N) ^ (d' + 1) := hbound
            exact Nat.lt_of_mul_lt_mul_left hmul
          obtain ⟨ρ₁, hρ₁W⟩ := bsw_dag_aux N k w₀ hN hk hkN m' V' d'
            (restrictCNF l φ) π₁ hV'nd hV'm hV'N
            (Nat.le_trans (restrictCNF_width_le l φ) hφW) hvars₁ hbound₁
          let σ₁ := addLitLines (negLit l) ρ₁.lines ++ φ
          have hσ₁ : DagDer φ σ₁ := dagDer_addLit l ρ₁.valid
          have hunit : [negLit l] ∈ σ₁ :=
            List.mem_append_left _ (List.mem_map.mpr ⟨[], ρ₁.refutes, rfl⟩)
          have hσ₁W : cnfWidth σ₁ ≤ max w₀ k + (d' + 1) := by
            rw [cnfWidth_append]
            have hadd := cnfWidth_addLitLines (negLit l) ρ₁.lines
            unfold DagResRefutation.width at hρ₁W
            exact Nat.max_le.mpr ⟨by omega, by omega⟩
          -- Branch 2: restrict by `negLit l = true`, keeping `d' + 1` and shrinking `m'`
          let π₀ := restrictDagRef (negLit l) π
          have hvars₀ : ∀ c ∈ π₀.lines, ∀ x ∈ c, x.var ∈ V' := by
            intro c hc x hx
            rcases List.mem_filterMap.mp hc with ⟨c₀, hc₀, hrc⟩
            exact List.mem_filter.mpr
              ⟨hvars c₀ hc₀ x (restrictClause_subset hrc x hx).1,
               decide_eq_true (by have := restrictClause_var_ne hrc hx; exact this)⟩
          have hbound₀ : (fatClauses k π₀.lines).length * (2 * N - k) ^ (d' + 1) <
              (2 * N) ^ (d' + 1) := by
            have hle := fatClauses_restrict_le_self k (negLit l) π.lines
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbound
          obtain ⟨ρ₀, hρ₀W⟩ := bsw_dag_aux N k w₀ hN hk hkN m' V' (d' + 1)
            (restrictCNF (negLit l) φ) π₀ hV'nd hV'm hV'N
            (Nat.le_trans (restrictCNF_width_le (negLit l) φ) hφW) hvars₀ hbound₀
          exact dagDer_of_unit_and_restrict l (by omega) hσ₁ hunit hσ₁W ρ₀ hρ₀W

/-- **Ben-Sasson–Wigderson (2001) Size–Width Trade-off (General DAG Resolution):**
For any CNF `φ` over `n ≥ 1` variables of initial width `≤ w₀` and any parameters `1 ≤ k ≤ 2 * n`
and `d : Nat`, if `φ` has a general DAG Resolution refutation `π` satisfying
`π.size * (2 * n - k) ^ d < (2 * n) ^ d`, then `φ` has a DAG Resolution refutation
of width at most `max w₀ k + d`. -/
theorem bsw_dag_size_width {n k w₀ d : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ 2 * n)
    {φ : CNF} (hφW : cnfWidth φ ≤ w₀) (hφV : ∀ c ∈ φ, ∀ l ∈ c, l.var < n)
    (π : DagResRefutation φ) (hsize : π.size * (2 * n - k) ^ d < (2 * n) ^ d) :
    ∃ ρ : DagResRefutation φ, ρ.width ≤ max w₀ k + d := by
  obtain ⟨π', hsz', hvars'⟩ := project_dagRes_vars n hφV π
  have hfat_le : (fatClauses k π'.lines).length ≤ π'.size := List.length_filter_le _ _
  have hbound : (fatClauses k π'.lines).length * (2 * n - k) ^ d < (2 * n) ^ d :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans hfat_le hsz')) hsize
  exact bsw_dag_aux n k w₀ hn hk hkn n (List.range n) d φ π'
    List.nodup_range (by rw [List.length_range]; exact Nat.le_refl n)
    (by rw [List.length_range]; exact Nat.le_refl n)
    hφW (fun c hc l hl => List.mem_range.mpr (hvars' c hc l hl)) hbound

/-- **BSW General DAG Resolution Size Lower Bound (Exact Integer Form):**
If every DAG Resolution refutation of `φ` has width `> max w₀ k + d`, then every
DAG Resolution refutation `π` of `φ` satisfies `(2 * n) ^ d ≤ π.size * (2 * n - k) ^ d`. -/
theorem bsw_dag_size_lower_bound {n k w₀ d : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ 2 * n)
    {φ : CNF} (hφW : cnfWidth φ ≤ w₀) (hφV : ∀ c ∈ φ, ∀ l ∈ c, l.var < n)
    (hwidth : ∀ ρ : DagResRefutation φ, max w₀ k + d < ρ.width)
    (π : DagResRefutation φ) :
    (2 * n) ^ d ≤ π.size * (2 * n - k) ^ d :=
  Classical.byContradiction fun hlt => by
    have hlt' : π.size * (2 * n - k) ^ d < (2 * n) ^ d := Nat.lt_of_not_ge hlt
    obtain ⟨ρ, hρW⟩ := bsw_dag_size_width hn hk hkn hφW hφV π hlt'
    have := hwidth ρ
    omega

private theorem bernoulli_aux (a b : Nat) :
    ∀ r : Nat, a ^ (r + 1) + (r + 1) * b * a ^ r ≤ (a + b) ^ (r + 1)
  | 0 => by simp
  | r + 1 => by
    have ih := bernoulli_aux a b r
    have hmul : (a ^ (r + 1) + (r + 1) * b * a ^ r) * (a + b) ≤ (a + b) ^ (r + 1) * (a + b) :=
      Nat.mul_le_mul_right (a + b) ih
    rw [← Nat.pow_succ] at hmul
    have hexp :
        (a ^ (r + 1) + (r + 1) * b * a ^ r) * (a + b) =
        a ^ (r + 2) + (r + 2) * b * a ^ (r + 1) + (r + 1) * b * a ^ r * b := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : a ^ (r + 1) * a = a ^ (r + 2) := (Nat.pow_succ a (r + 1)).symm
      have h2 : (r + 1) * b * a ^ r * a = (r + 1) * b * a ^ (r + 1) := by
        rw [Nat.mul_assoc, Nat.pow_succ]
      have h3 : a ^ (r + 1) * b = b * a ^ (r + 1) := Nat.mul_comm _ _
      have h4 : (r + 2) * b * a ^ (r + 1) = (r + 1) * b * a ^ (r + 1) + b * a ^ (r + 1) := by
        rw [Nat.succ_mul, Nat.add_mul]
      rw [h1, h2, h3, h4]
      omega
    rw [hexp] at hmul
    exact Nat.le_trans (Nat.le_add_right _ _) hmul

private theorem bernoulli_two_pow {a b r : Nat} (hr : 1 ≤ r) (hab : a ≤ r * b) :
    2 * a ^ r ≤ (a + b) ^ r := by
  cases r with
  | zero => omega
  | succ r' =>
    have hb := bernoulli_aux a b r'
    have hle : a * a ^ r' ≤ (r' + 1) * b * a ^ r' := Nat.mul_le_mul_right _ hab
    have hpow : a ^ (r' + 1) = a * a ^ r' := by rw [Nat.pow_succ']
    omega

/-- **BSW Explicit Base-2 Exponential Lower Bound for General DAG Resolution:**
Whenever `1 ≤ n`, `1 ≤ k < 2 * n`, and `2 * n ≤ r * k`, if every DAG Resolution refutation
of `φ` has width strictly exceeding `max w₀ k + q * r`, then every DAG Resolution refutation
`π` of `φ` has size at least `2 ^ q` (yielding `2 ^ Ω((W - w₀)² / n)`). -/
theorem bsw_dag_exp_lower_bound {n k w₀ r q : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < 2 * n) (hrk : 2 * n ≤ r * k)
    {φ : CNF} (hφW : cnfWidth φ ≤ w₀) (hφV : ∀ c ∈ φ, ∀ l ∈ c, l.var < n)
    (hwidth : ∀ ρ : DagResRefutation φ, max w₀ k + q * r < ρ.width)
    (π : DagResRefutation φ) :
    2 ^ q ≤ π.size := by
  have hr1 : 1 ≤ r := by
    cases r with
    | zero => simp at hrk; omega
    | succ _ => omega
  have hbsw := bsw_dag_size_lower_bound hn hk (Nat.le_of_lt hkn) hφW hφV hwidth π
  have hbern : 2 * (2 * n - k) ^ r ≤ (2 * n) ^ r := by
    have h := bernoulli_two_pow (a := 2 * n - k) (b := k) hr1 (by omega)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt hkn)] at h
  have hpow : (2 * (2 * n - k) ^ r) ^ q ≤ ((2 * n) ^ r) ^ q :=
    Nat.pow_le_pow_left hbern q
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r q] at hpow
  have hcomb : 2 ^ q * (2 * n - k) ^ (q * r) ≤ π.size * (2 * n - k) ^ (q * r) :=
    Nat.le_trans hpow hbsw
  have hpos : 0 < (2 * n - k) ^ (q * r) := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hcomb hpos

/-! ## Section 6: Ben-Sasson–Wigderson Size–Width Trade-off for Tree-Like Resolution -/

/-- Restrict a tree-like Resolution derivation by setting `l = true`, yielding a derivation
of a subclause `c'' ⊆ c'` from `restrictCNF l φ` with no increase in leaves. -/
private theorem treeRes_restrict (l : Literal) {φ : CNF} :
    ∀ {c : Clause} (π : TreeRes φ c) {c' : Clause},
      restrictClause l c = some c' →
      ∃ c'' : Clause, (∀ x ∈ c'', x ∈ c') ∧
        ∃ π' : TreeRes (restrictCNF l φ) c'', π'.leaves ≤ π.leaves := by
  intro c π
  induction π with
  | axiom_ c hc =>
    intro c' hrc
    exact ⟨c', fun _ hx => hx, .axiom_ c' (List.mem_filterMap.mpr ⟨c, hc, hrc⟩), Nat.le_refl 1⟩
  | resolve v c₁ c₂ c hsub₁ hsub₂ left right ihL ihR =>
    intro c' hrc
    have hl_not_c : l ∉ c := by
      unfold restrictClause at hrc
      split at hrc
      · cases hrc
      · assumption
    have hc'_eq : c' = c.filter (fun x => decide (x ≠ negLit l)) := by
      unfold restrictClause at hrc
      simp only [hl_not_c, ↓reduceIte, Option.some.injEq] at hrc
      exact hrc.symm
    by_cases hv : v = l.var
    · cases hlneg : l.neg with
      | false =>
        have hl_eq : l = ⟨v, false⟩ := by cases l; simp_all
        have hnl_eq : negLit l = ⟨v, true⟩ := by rw [hl_eq]; rfl
        have hl_not_c₂ : l ∉ c₂ := fun hmem =>
          (hsub₂ l hmem).elim (fun h => by rw [hl_eq] at h; cases h) hl_not_c
        let c₂' := c₂.filter (fun x => decide (x ≠ negLit l))
        have hrc₂ : restrictClause l c₂ = some c₂' := by
          unfold restrictClause; simp [hl_not_c₂, c₂']
        obtain ⟨c₂'', hsub₂'', π₂', hL₂⟩ := ihR hrc₂
        refine ⟨c₂'', ?_, π₂', by simp only [TreeRes.leaves]; omega⟩
        intro x hx
        have hf := List.mem_filter.mp (hsub₂'' x hx)
        have hne : x ≠ ⟨v, true⟩ := hnl_eq ▸ of_decide_eq_true hf.2
        rcases hsub₂ x hf.1 with heq | hxc
        · exact absurd heq hne
        · rw [hc'_eq]; exact List.mem_filter.mpr ⟨hxc, hf.2⟩
      | true =>
        have hl_eq : l = ⟨v, true⟩ := by cases l; simp_all
        have hnl_eq : negLit l = ⟨v, false⟩ := by rw [hl_eq]; rfl
        have hl_not_c₁ : l ∉ c₁ := fun hmem =>
          (hsub₁ l hmem).elim (fun h => by rw [hl_eq] at h; cases h) hl_not_c
        let c₁' := c₁.filter (fun x => decide (x ≠ negLit l))
        have hrc₁ : restrictClause l c₁ = some c₁' := by
          unfold restrictClause; simp [hl_not_c₁, c₁']
        obtain ⟨c₁'', hsub₁'', π₁', hL₁⟩ := ihL hrc₁
        refine ⟨c₁'', ?_, π₁', by simp only [TreeRes.leaves]; omega⟩
        intro x hx
        have hf := List.mem_filter.mp (hsub₁'' x hx)
        have hne : x ≠ ⟨v, false⟩ := hnl_eq ▸ of_decide_eq_true hf.2
        rcases hsub₁ x hf.1 with heq | hxc
        · exact absurd heq hne
        · rw [hc'_eq]; exact List.mem_filter.mpr ⟨hxc, hf.2⟩
    · have hl_ne_f : l ≠ ⟨v, false⟩ := fun h => hv (by rw [h])
      have hl_ne_t : l ≠ ⟨v, true⟩ := fun h => hv (by rw [h])
      have hl_not_c₁ : l ∉ c₁ := fun hmem => (hsub₁ l hmem).elim hl_ne_f hl_not_c
      have hl_not_c₂ : l ∉ c₂ := fun hmem => (hsub₂ l hmem).elim hl_ne_t hl_not_c
      let c₁' := c₁.filter (fun x => decide (x ≠ negLit l))
      let c₂' := c₂.filter (fun x => decide (x ≠ negLit l))
      have hrc₁ : restrictClause l c₁ = some c₁' := by
        unfold restrictClause; simp [hl_not_c₁, c₁']
      have hrc₂ : restrictClause l c₂ = some c₂' := by
        unfold restrictClause; simp [hl_not_c₂, c₂']
      obtain ⟨c₁'', hsub₁'', π₁', hL₁⟩ := ihL hrc₁
      obtain ⟨c₂'', hsub₂'', π₂', hL₂⟩ := ihR hrc₂
      have hsub₁' : ∀ x ∈ c₁'', x = ⟨v, false⟩ ∨ x ∈ c' := by
        intro x hx
        have hf := List.mem_filter.mp (hsub₁'' x hx)
        rcases hsub₁ x hf.1 with heq | hxc
        · exact Or.inl heq
        · rw [hc'_eq]; exact Or.inr (List.mem_filter.mpr ⟨hxc, hf.2⟩)
      have hsub₂' : ∀ x ∈ c₂'', x = ⟨v, true⟩ ∨ x ∈ c' := by
        intro x hx
        have hf := List.mem_filter.mp (hsub₂'' x hx)
        rcases hsub₂ x hf.1 with heq | hxc
        · exact Or.inl heq
        · rw [hc'_eq]; exact Or.inr (List.mem_filter.mpr ⟨hxc, hf.2⟩)
      exact ⟨c', fun _ hx => hx,
        .resolve v c₁'' c₂'' c' hsub₁' hsub₂' π₁' π₂',
        by simp only [TreeRes.leaves]; omega⟩

private theorem restrictClause_singleton_unit (l : Literal) {c : Clause}
    (hsub : ∀ x ∈ c, x = negLit l) :
    restrictClause l c = some [] := by
  unfold restrictClause
  have hnot : l ∉ c := fun h => negLit_ne l (hsub l h).symm
  simp only [hnot, ↓reduceIte]
  congr 1
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp [hsub x hx]

private theorem bsw_tree_aux (w₀ : Nat) :
    ∀ (m : Nat) (d : Nat) (φ : CNF) (π : TreeResRefutation φ),
      π.leaves ≤ m → cnfWidth φ ≤ w₀ → π.leaves < 2 ^ d →
      ∃ ρ : DagResRefutation φ, ρ.width ≤ w₀ + d
  | m, d, φ, π, hlm, hφW, hlt => by
    cases π with
    | axiom_ _ hax =>
      refine ⟨⟨[[]], .cons (Or.inl hax) .nil, List.mem_cons_self⟩, ?_⟩
      simp [DagResRefutation.width, cnfWidth_cons, cnfWidth_nil, clauseWidth_nil]
    | resolve v c₁ c₂ _ hsub₁ hsub₂ left right =>
      have hLp := left.leaves_pos
      have hRp := right.leaves_pos
      simp only [TreeRes.leaves] at hlm hlt
      cases m with
      | zero => omega
      | succ m' =>
        cases d with
        | zero => simp at hlt; omega
        | succ d' =>
          have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by
            rw [Nat.pow_succ]; omega
          have hc₁_unit : ∀ x ∈ c₁, x = negLit ⟨v, true⟩ := fun x hx =>
            (hsub₁ x hx).elim id (fun h => by cases h)
          have hc₂_unit : ∀ x ∈ c₂, x = negLit ⟨v, false⟩ := fun x hx =>
            (hsub₂ x hx).elim id (fun h => by cases h)
          obtain ⟨cL'', hLsub, πL', hLL⟩ :=
            treeRes_restrict ⟨v, true⟩ left (restrictClause_singleton_unit ⟨v, true⟩ hc₁_unit)
          have hcL_nil : cL'' = [] := by
            cases cL'' with
            | nil => rfl
            | cons x _ => cases hLsub x List.mem_cons_self
          subst hcL_nil
          obtain ⟨cR'', hRsub, πR', hRL⟩ :=
            treeRes_restrict ⟨v, false⟩ right (restrictClause_singleton_unit ⟨v, false⟩ hc₂_unit)
          have hcR_nil : cR'' = [] := by
            cases cR'' with
            | nil => rfl
            | cons x _ => cases hRsub x List.mem_cons_self
          subst hcR_nil
          by_cases hbranch : left.leaves < 2 ^ d'
          · -- Left subtree has `< 2 ^ d'` leaves
            obtain ⟨ρ₁, hρ₁W⟩ := bsw_tree_aux w₀ m' d' (restrictCNF ⟨v, true⟩ φ) πL'
              (by omega) (Nat.le_trans (restrictCNF_width_le _ φ) hφW) (by omega)
            let σ₁ := addLitLines (negLit ⟨v, true⟩) ρ₁.lines ++ φ
            have hσ₁ : DagDer φ σ₁ := dagDer_addLit ⟨v, true⟩ ρ₁.valid
            have hunit : [negLit ⟨v, true⟩] ∈ σ₁ :=
              List.mem_append_left _ (List.mem_map.mpr ⟨[], ρ₁.refutes, rfl⟩)
            have hσ₁W : cnfWidth σ₁ ≤ w₀ + (d' + 1) := by
              rw [cnfWidth_append]
              have hadd := cnfWidth_addLitLines (negLit ⟨v, true⟩) ρ₁.lines
              unfold DagResRefutation.width at hρ₁W
              exact Nat.max_le.mpr ⟨by omega, by omega⟩
            obtain ⟨ρ₀, hρ₀W⟩ := bsw_tree_aux w₀ m' (d' + 1) (restrictCNF ⟨v, false⟩ φ) πR'
              (by omega) (Nat.le_trans (restrictCNF_width_le _ φ) hφW) (by omega)
            exact dagDer_of_unit_and_restrict ⟨v, true⟩ (by omega) hσ₁ hunit hσ₁W ρ₀ hρ₀W
          · -- Right subtree has `< 2 ^ d'` leaves
            obtain ⟨ρ₁, hρ₁W⟩ := bsw_tree_aux w₀ m' d' (restrictCNF ⟨v, false⟩ φ) πR'
              (by omega) (Nat.le_trans (restrictCNF_width_le _ φ) hφW) (by omega)
            let σ₁ := addLitLines (negLit ⟨v, false⟩) ρ₁.lines ++ φ
            have hσ₁ : DagDer φ σ₁ := dagDer_addLit ⟨v, false⟩ ρ₁.valid
            have hunit : [negLit ⟨v, false⟩] ∈ σ₁ :=
              List.mem_append_left _ (List.mem_map.mpr ⟨[], ρ₁.refutes, rfl⟩)
            have hσ₁W : cnfWidth σ₁ ≤ w₀ + (d' + 1) := by
              rw [cnfWidth_append]
              have hadd := cnfWidth_addLitLines (negLit ⟨v, false⟩) ρ₁.lines
              unfold DagResRefutation.width at hρ₁W
              exact Nat.max_le.mpr ⟨by omega, by omega⟩
            obtain ⟨ρ₀, hρ₀W⟩ := bsw_tree_aux w₀ m' (d' + 1) (restrictCNF ⟨v, true⟩ φ) πL'
              (by omega) (Nat.le_trans (restrictCNF_width_le _ φ) hφW) (by omega)
            exact dagDer_of_unit_and_restrict ⟨v, false⟩ (by omega) hσ₁ hunit hσ₁W ρ₀ hρ₀W

/-- **Ben-Sasson–Wigderson (2001) Tree-Like Size–Width Trade-off:**
If `φ` has initial width `≤ w₀` and admits a tree-like Resolution refutation with
strictly fewer than `2 ^ d` leaves, then `φ` admits a DAG Resolution refutation
of width at most `w₀ + d`. -/
theorem bsw_tree_size_width {w₀ d : Nat} {φ : CNF} (hφW : cnfWidth φ ≤ w₀)
    (π : TreeResRefutation φ) (hlt : π.leaves < 2 ^ d) :
    ∃ ρ : DagResRefutation φ, ρ.width ≤ w₀ + d :=
  bsw_tree_aux w₀ π.leaves d φ π (Nat.le_refl _) hφW hlt

/-- **BSW Tree-Like Resolution Size Lower Bound:**
If every DAG Resolution refutation of `φ` has width `> w₀ + d`, then every tree-like
Resolution refutation `π` of `φ` has at least `2 ^ d` leaves. -/
theorem bsw_tree_size_lower_bound {w₀ d : Nat} {φ : CNF} (hφW : cnfWidth φ ≤ w₀)
    (hwidth : ∀ ρ : DagResRefutation φ, w₀ + d < ρ.width)
    (π : TreeResRefutation φ) :
    2 ^ d ≤ π.leaves :=
  Classical.byContradiction fun hlt => by
    obtain ⟨ρ, hρW⟩ := bsw_tree_size_width hφW π (Nat.lt_of_not_ge hlt)
    have := hwidth ρ
    omega

end Theory.Frontier.BSWWidthSize
