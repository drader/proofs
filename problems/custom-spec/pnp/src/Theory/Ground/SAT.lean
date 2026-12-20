import Core.Defs

/-!
# Ground Theory — Boolean Satisfiability (`CNF-SAT` & `3-SAT`)

Formalizes propositional CNF formulas, `3-SAT`, finite-assignment equivalence,
Tseitin-style clause splitting (`CNF-SAT` → `3-SAT` equisatisfiability),
and a prefix-free binary encoding `encodeCNF` / `decodeCNF` defining the
decision language `ThreeSATLang : DecisionLanguage`.
-/

namespace Theory.Ground.SAT

open Core.Defs

/-! ## Syntax & Semantics of CNF and 3-CNF -/

/-- A propositional literal: variable index `var` and polarity (`neg = true` means `¬x_var`). -/
structure Literal where
  var : Nat
  neg : Bool
  deriving DecidableEq, Repr

/-- Disjunction of literals. -/
abbrev Clause := List Literal

/-- Conjunction of clauses (Conjunctive Normal Form). -/
abbrev CNF := List Clause

/-- A formula is in 3-CNF if every clause has at most 3 literals. -/
def Is3CNF (φ : CNF) : Prop :=
  ∀ c ∈ φ, c.length ≤ 3

/-- Total truth assignment mapping variable indices to Booleans. -/
abbrev Assignment := Nat → Bool

/-- Evaluate a literal under an assignment. -/
def evalLit (l : Literal) (a : Assignment) : Bool :=
  if l.neg then !(a l.var) else a l.var

/-- Evaluate a clause (disjunction of literals); empty clause is `false`. -/
def evalClause : Clause → Assignment → Bool
  | [], _ => false
  | l :: ls, a => evalLit l a || evalClause ls a

/-- Evaluate a CNF formula (conjunction of clauses); empty CNF is `true`. -/
def evalCNF : CNF → Assignment → Bool
  | [], _ => true
  | c :: cs, a => evalClause c a && evalCNF cs a

/-- A CNF formula is satisfiable if some truth assignment evaluates it to `true`. -/
def Satisfiable (φ : CNF) : Prop :=
  ∃ a : Assignment, evalCNF φ a = true

/-- A 3-CNF formula is in 3-SAT iff it is 3-CNF and satisfiable. -/
def Satisfiable3CNF (φ : CNF) : Prop :=
  Is3CNF φ ∧ Satisfiable φ

/-! ## Basic Semantic Properties -/

theorem evalCNF_nil (a : Assignment) : evalCNF [] a = true := rfl

theorem evalCNF_append (φ₁ φ₂ : CNF) (a : Assignment) :
    evalCNF (φ₁ ++ φ₂) a = (evalCNF φ₁ a && evalCNF φ₂ a) := by
  induction φ₁ with
  | nil => simp [evalCNF]
  | cons c cs ih =>
    simp [evalCNF, ih, Bool.and_assoc]

theorem evalClause_append (c₁ c₂ : Clause) (a : Assignment) :
    evalClause (c₁ ++ c₂) a = (evalClause c₁ a || evalClause c₂ a) := by
  induction c₁ with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp [evalClause, ih, Bool.or_assoc]

theorem evalCNF_eq_true_iff (φ : CNF) (a : Assignment) :
    evalCNF φ a = true ↔ ∀ c ∈ φ, evalClause c a = true := by
  induction φ with
  | nil => simp [evalCNF]
  | cons c cs ih =>
    simp [evalCNF, Bool.and_eq_true, ih]

theorem unsat_of_empty_clause {φ : CNF} (h : [] ∈ φ) : ¬ Satisfiable φ := by
  rintro ⟨a, ha⟩
  have h0 := (evalCNF_eq_true_iff φ a).mp ha [] h
  simp [evalClause] at h0

/-! ## Variable Bounds & Finite Assignments -/

/-- Strict upper bound on all variable indices occurring in a clause. -/
def clauseMaxVar : Clause → Nat
  | [] => 0
  | l :: ls => max (l.var + 1) (clauseMaxVar ls)

/-- Strict upper bound on all variable indices occurring in a CNF formula. -/
def cnfMaxVar : CNF → Nat
  | [] => 0
  | c :: cs => max (clauseMaxVar c) (cnfMaxVar cs)

theorem lit_lt_clauseMaxVar {l : Literal} {c : Clause} (h : l ∈ c) :
    l.var < clauseMaxVar c := by
  induction c with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp only [clauseMaxVar]
      omega
    · have := ih hmem
      simp only [clauseMaxVar]
      omega

theorem clauseMaxVar_le_cnfMaxVar {c : Clause} {φ : CNF} (h : c ∈ φ) :
    clauseMaxVar c ≤ cnfMaxVar φ := by
  induction φ with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp only [cnfMaxVar]
      omega
    · have := ih hmem
      simp only [cnfMaxVar]
      omega

theorem evalClause_congr (c : Clause) (a₁ a₂ : Assignment)
    (h : ∀ v < clauseMaxVar c, a₁ v = a₂ v) :
    evalClause c a₁ = evalClause c a₂ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalClause, evalLit]
    have hl : a₁ l.var = a₂ l.var := h l.var (by simp [clauseMaxVar]; omega)
    have hls : evalClause ls a₁ = evalClause ls a₂ :=
      ih (fun v hv => h v (by simp [clauseMaxVar]; omega))
    rw [hl, hls]

theorem evalCNF_congr (φ : CNF) (a₁ a₂ : Assignment)
    (h : ∀ v < cnfMaxVar φ, a₁ v = a₂ v) :
    evalCNF φ a₁ = evalCNF φ a₂ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCNF]
    have hc : evalClause c a₁ = evalClause c a₂ :=
      evalClause_congr c a₁ a₂ (fun v hv => h v (by simp [cnfMaxVar]; omega))
    have hcs : evalCNF cs a₁ = evalCNF cs a₂ :=
      ih (fun v hv => h v (by simp [cnfMaxVar]; omega))
    rw [hc, hcs]

/-- Convert a finite bitstring witness into a total truth assignment (defaulting to `false`). -/
def bitstringToAssignment (w : Bitstring) : Assignment :=
  fun i => w.getD i false

private theorem getD_ofFn (n : Nat) (a : Assignment) :
    ∀ i < n, (List.ofFn (fun j : Fin n => a j.val)).getD i false = a i := by
  intro i hi
  simp [List.getD_eq_getElem?_getD, hi]

/-- A CNF formula is satisfiable iff it is satisfied by a finite bitstring
of length `cnfMaxVar φ`. -/
theorem satisfiable_iff_fin_assignment (φ : CNF) :
    Satisfiable φ ↔
      ∃ w : Bitstring, w.length = cnfMaxVar φ ∧ evalCNF φ (bitstringToAssignment w) = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun j : Fin (cnfMaxVar φ) => a j.val), by simp, ?_⟩
    rw [evalCNF_congr φ (bitstringToAssignment (List.ofFn (fun j : Fin (cnfMaxVar φ) => a j.val))) a]
    · exact ha
    · intro v hv
      exact getD_ofFn (cnfMaxVar φ) a v hv
  · rintro ⟨w, _, hw⟩
    exact ⟨bitstringToAssignment w, hw⟩

/-! ## Tseitin-Style Clause Splitting (`CNF-SAT` → `3-SAT`) -/

/-- Update an assignment at a single variable `v`. -/
def updateAssign (a : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun i => if i = v then b else a i

theorem evalLit_update_ne (l : Literal) (a : Assignment) (v : Nat) (b : Bool)
    (hne : l.var ≠ v) :
    evalLit l (updateAssign a v b) = evalLit l a := by
  simp [evalLit, updateAssign, hne]

/-- One-step equisatisfiability for splitting a clause of length ≥ 4 using a fresh variable `v`. -/
theorem split_step_equisat (l₁ l₂ l₃ l₄ : Literal) (rest : Clause) (φ : CNF) (v : Nat)
    (hv_c : clauseMaxVar (l₁ :: l₂ :: l₃ :: l₄ :: rest) ≤ v)
    (hv_φ : cnfMaxVar φ ≤ v) :
    Satisfiable ((l₁ :: l₂ :: l₃ :: l₄ :: rest) :: φ) ↔
    Satisfiable ([l₁, l₂, Literal.mk v false] :: (Literal.mk v true :: l₃ :: l₄ :: rest) :: φ) := by
  have h1 : l₁.var < v := by simp [clauseMaxVar] at hv_c; omega
  have h2 : l₂.var < v := by simp [clauseMaxVar] at hv_c; omega
  have htail : clauseMaxVar (l₃ :: l₄ :: rest) ≤ v := by simp only [clauseMaxVar] at hv_c ⊢; omega
  constructor
  · rintro ⟨a, ha⟩
    simp only [evalCNF, Bool.and_eq_true] at ha
    rcases ha with ⟨hc, hφ⟩
    by_cases h12 : evalLit l₁ a = true ∨ evalLit l₂ a = true
    · refine ⟨updateAssign a v false, ?_⟩
      have hφ' : evalCNF φ (updateAssign a v false) = true := by
        rw [evalCNF_congr φ (updateAssign a v false) a]
        · exact hφ
        · intro u hu
          have hne : u ≠ v := by omega
          simp [updateAssign, hne]
      have hl1 : evalLit l₁ (updateAssign a v false) = evalLit l₁ a :=
        evalLit_update_ne l₁ a v false (by omega)
      have hl2 : evalLit l₂ (updateAssign a v false) = evalLit l₂ a :=
        evalLit_update_ne l₂ a v false (by omega)
      simp only [evalCNF, evalClause, Bool.and_eq_true, Bool.or_eq_true, hφ', and_true]
      constructor
      · rw [hl1, hl2]
        rcases h12 with h | h
        · left; exact h
        · right; left; exact h
      · left
        simp [evalLit, updateAssign]
    · have hrest : evalClause (l₃ :: l₄ :: rest) a = true := by
        simp only [evalClause, Bool.or_eq_true] at hc
        rcases hc with h | h | h
        · exact absurd (Or.inl h) h12
        · exact absurd (Or.inr h) h12
        · simpa [evalClause, Bool.or_eq_true] using h
      refine ⟨updateAssign a v true, ?_⟩
      have hφ' : evalCNF φ (updateAssign a v true) = true := by
        rw [evalCNF_congr φ (updateAssign a v true) a]
        · exact hφ
        · intro u hu
          have hne : u ≠ v := by omega
          simp [updateAssign, hne]
      have hrest' : evalClause (l₃ :: l₄ :: rest) (updateAssign a v true) = true := by
        rw [evalClause_congr (l₃ :: l₄ :: rest) (updateAssign a v true) a]
        · exact hrest
        · intro u hu
          have hne : u ≠ v := by omega
          simp [updateAssign, hne]
      simp only [evalCNF, evalClause, Bool.and_eq_true, Bool.or_eq_true, hφ', and_true]
      constructor
      · right; right; left
        simp [evalLit, updateAssign]
      · right
        simpa [evalClause, Bool.or_eq_true] using hrest'
  · rintro ⟨a, ha⟩
    simp only [evalCNF, Bool.and_eq_true] at ha
    rcases ha with ⟨hc1, hc2, hφ⟩
    refine ⟨a, ?_⟩
    simp only [evalCNF, Bool.and_eq_true]
    refine ⟨?_, hφ⟩
    cases hav : a v
    · have hv_lit : evalLit (Literal.mk v false) a = false := by simp [evalLit, hav]
      simp only [evalClause, hv_lit, Bool.or_false, Bool.or_eq_true] at hc1
      simp only [evalClause, Bool.or_eq_true]
      rcases hc1 with h | h
      · left; exact h
      · right; left; exact h
    · have hv_lit : evalLit (Literal.mk v true) a = false := by simp [evalLit, hav]
      simp only [evalClause, hv_lit, Bool.false_or, Bool.or_eq_true] at hc2
      simp only [evalClause, Bool.or_eq_true]
      right; right
      exact hc2

/-- Recursively split a single clause into equisatisfiable 3-CNF clauses using fresh
variable indices starting at `fresh`. Returns `(clauses, nextFresh)`. -/
def splitClause (fresh : Nat) : Clause → CNF × Nat
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let (more, nextFresh) := splitClause (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)
    ([l₁, l₂, Literal.mk fresh false] :: more, nextFresh)
  | c => ([c], fresh)
termination_by c => c.length

theorem splitClause_is3CNF (fresh : Nat) (c : Clause) :
    Is3CNF (splitClause fresh c).1 := by
  match c with
  | [] =>
    intro cl hcl
    simp [splitClause] at hcl
    subst hcl; simp
  | [l₁] =>
    intro cl hcl
    simp [splitClause] at hcl
    subst hcl; simp
  | [l₁, l₂] =>
    intro cl hcl
    simp [splitClause] at hcl
    subst hcl; simp
  | [l₁, l₂, l₃] =>
    intro cl hcl
    simp [splitClause] at hcl
    subst hcl; simp
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    have ih := splitClause_is3CNF (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)
    intro cl hcl
    simp only [splitClause, List.mem_cons] at hcl
    rcases hcl with rfl | hmem
    · simp
    · exact ih cl hmem
termination_by c.length

theorem splitClause_fresh_le (fresh : Nat) (c : Clause) :
    fresh ≤ (splitClause fresh c).2 := by
  match c with
  | [] | [_] | [_, _] | [_, _, _] =>
    simp [splitClause]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    have ih := splitClause_fresh_le (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)
    simp only [splitClause]
    omega
termination_by c.length

theorem splitClause_maxVar (fresh : Nat) (c : Clause) (hc : clauseMaxVar c ≤ fresh) :
    cnfMaxVar (splitClause fresh c).1 ≤ (splitClause fresh c).2 := by
  match c with
  | [] | [_] | [_, _] | [_, _, _] =>
    simp only [splitClause, cnfMaxVar]
    omega
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    have htail : clauseMaxVar (Literal.mk fresh true :: l₃ :: l₄ :: rest) ≤ fresh + 1 := by
      simp only [clauseMaxVar] at hc ⊢
      omega
    have ih := splitClause_maxVar (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest) htail
    have hle := splitClause_fresh_le (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)
    simp only [splitClause, cnfMaxVar, clauseMaxVar] at hc ⊢
    omega
termination_by c.length

theorem splitClause_equisat (fresh : Nat) (c : Clause) (φ : CNF)
    (hc : clauseMaxVar c ≤ fresh) (hφ : cnfMaxVar φ ≤ fresh) :
    Satisfiable (c :: φ) ↔ Satisfiable ((splitClause fresh c).1 ++ φ) := by
  match c with
  | [] | [_] | [_, _] | [_, _, _] =>
    simp [splitClause]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    have h1 := split_step_equisat l₁ l₂ l₃ l₄ rest φ fresh hc hφ
    have htail_bound : clauseMaxVar (Literal.mk fresh true :: l₃ :: l₄ :: rest) ≤ fresh + 1 := by
      simp only [clauseMaxVar] at hc ⊢
      omega
    have hφ1_bound : cnfMaxVar ([l₁, l₂, Literal.mk fresh false] :: φ) ≤ fresh + 1 := by
      simp only [cnfMaxVar, clauseMaxVar] at hc hφ ⊢
      omega
    have ih := splitClause_equisat (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)
      ([l₁, l₂, Literal.mk fresh false] :: φ) htail_bound hφ1_bound
    have hperm1 :
        Satisfiable ([l₁, l₂, Literal.mk fresh false] :: (Literal.mk fresh true :: l₃ :: l₄ :: rest) :: φ) ↔
        Satisfiable ((Literal.mk fresh true :: l₃ :: l₄ :: rest) :: [l₁, l₂, Literal.mk fresh false] :: φ) := by
      constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;>
        simpa [evalCNF, Bool.and_left_comm] using ha
    have hperm2 :
        Satisfiable ((splitClause (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)).1 ++
          [l₁, l₂, Literal.mk fresh false] :: φ) ↔
        Satisfiable ([l₁, l₂, Literal.mk fresh false] ::
          ((splitClause (fresh + 1) (Literal.mk fresh true :: l₃ :: l₄ :: rest)).1 ++ φ)) := by
      constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;>
        simpa [evalCNF_append, evalCNF, Bool.and_left_comm, Bool.and_assoc] using ha
    simp only [splitClause, List.cons_append]
    exact h1.trans (hperm1.trans (ih.trans hperm2))
termination_by c.length

/-- Convert an arbitrary CNF formula into an equisatisfiable 3-CNF formula. -/
def to3CNFAux (fresh : Nat) : CNF → CNF × Nat
  | [] => ([], fresh)
  | c :: cs =>
    let (c3, f1) := splitClause fresh c
    let (cs3, f2) := to3CNFAux f1 cs
    (c3 ++ cs3, f2)

/-- Top-level CNF-to-3-CNF transformation. -/
def to3CNF (φ : CNF) : CNF :=
  (to3CNFAux (cnfMaxVar φ) φ).1

theorem to3CNFAux_is3CNF (fresh : Nat) (φ : CNF) :
    Is3CNF (to3CNFAux fresh φ).1 := by
  induction φ generalizing fresh with
  | nil =>
    intro c hc
    cases hc
  | cons c cs ih =>
    intro cl hcl
    simp only [to3CNFAux, List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact splitClause_is3CNF fresh c cl h1
    · exact ih (splitClause fresh c).2 cl h2

theorem to3CNF_is3CNF (φ : CNF) : Is3CNF (to3CNF φ) :=
  to3CNFAux_is3CNF (cnfMaxVar φ) φ

theorem cnfMaxVar_append (φ₁ φ₂ : CNF) :
    cnfMaxVar (φ₁ ++ φ₂) = max (cnfMaxVar φ₁) (cnfMaxVar φ₂) := by
  induction φ₁ with
  | nil => simp [cnfMaxVar]
  | cons c cs ih =>
    simp only [List.cons_append, cnfMaxVar, ih]
    omega

theorem to3CNFAux_equisat (fresh : Nat) (φ acc : CNF)
    (hφ : cnfMaxVar φ ≤ fresh) (hacc : cnfMaxVar acc ≤ fresh) :
    Satisfiable (φ ++ acc) ↔ Satisfiable ((to3CNFAux fresh φ).1 ++ acc) := by
  induction φ generalizing fresh acc with
  | nil => simp [to3CNFAux]
  | cons c cs ih =>
    have hc : clauseMaxVar c ≤ fresh := by simp only [cnfMaxVar] at hφ; omega
    have hcs : cnfMaxVar cs ≤ fresh := by simp only [cnfMaxVar] at hφ; omega
    have hcs_acc : cnfMaxVar (cs ++ acc) ≤ fresh := by
      rw [cnfMaxVar_append]; omega
    have hstep1 := splitClause_equisat fresh c (cs ++ acc) hc hcs_acc
    have hf1 : fresh ≤ (splitClause fresh c).2 := splitClause_fresh_le fresh c
    have hc3_bound : cnfMaxVar (splitClause fresh c).1 ≤ (splitClause fresh c).2 :=
      splitClause_maxVar fresh c hc
    have hnew_acc : cnfMaxVar ((splitClause fresh c).1 ++ acc) ≤ (splitClause fresh c).2 := by
      rw [cnfMaxVar_append]; omega
    have hrec := ih (splitClause fresh c).2 ((splitClause fresh c).1 ++ acc)
      (Nat.le_trans hcs hf1) hnew_acc
    have hcomm1 :
        Satisfiable ((splitClause fresh c).1 ++ (cs ++ acc)) ↔
        Satisfiable (cs ++ ((splitClause fresh c).1 ++ acc)) := by
      constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;>
        simpa [evalCNF_append, Bool.and_left_comm, Bool.and_assoc] using ha
    have hcomm2 :
        Satisfiable ((to3CNFAux (splitClause fresh c).2 cs).1 ++ ((splitClause fresh c).1 ++ acc)) ↔
        Satisfiable (((splitClause fresh c).1 ++ (to3CNFAux (splitClause fresh c).2 cs).1) ++ acc) := by
      constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;>
        simpa [evalCNF_append, Bool.and_left_comm, Bool.and_assoc] using ha
    simp only [to3CNFAux, List.cons_append]
    exact hstep1.trans (hcomm1.trans (hrec.trans hcomm2))

/-- `to3CNF` preserves satisfiability for every CNF formula. -/
theorem to3CNF_equisat (φ : CNF) :
    Satisfiable φ ↔ Satisfiable (to3CNF φ) := by
  simpa [to3CNF, cnfMaxVar] using
    to3CNFAux_equisat (cnfMaxVar φ) φ [] (Nat.le_refl _) (Nat.zero_le _)

/-! ## Prefix-Free Binary Encoding of CNF & `ThreeSATLang` -/

/-- Prefix-free unary encoding of a natural number (`n` ones followed by a zero). -/
def encodeNat (n : Nat) : Bitstring :=
  List.replicate n true ++ [false]

/-- Decode a prefix-free unary natural number. -/
def decodeNat : Bitstring → Option (Nat × Bitstring)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeNat rest with
    | none => none
    | some (n, rest') => some (n + 1, rest')

theorem decodeNat_encodeNat (n : Nat) (rest : Bitstring) :
    decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : encodeNat (k + 1) ++ rest = true :: (encodeNat k ++ rest) := by
      simp [encodeNat, List.replicate_succ]
    rw [h, decodeNat, ih]

/-- Prefix-free binary encoding of a literal. -/
def encodeLit (l : Literal) : Bitstring :=
  l.neg :: encodeNat l.var

/-- Decode a prefix-free literal. -/
def decodeLit : Bitstring → Option (Literal × Bitstring)
  | [] => none
  | neg :: rest =>
    match decodeNat rest with
    | none => none
    | some (v, rest') => some (Literal.mk v neg, rest')

theorem decodeLit_encodeLit (l : Literal) (rest : Bitstring) :
    decodeLit (encodeLit l ++ rest) = some (l, rest) := by
  cases l with
  | mk v neg =>
    simp [encodeLit, decodeLit, decodeNat_encodeNat]

/-- Prefix-free encoding of a list using `true` (cons) and `false` (nil) tags. -/
def encodeList {α : Type} (enc : α → Bitstring) : List α → Bitstring
  | [] => [false]
  | a :: as => true :: enc a ++ encodeList enc as

/-- Decode a prefix-free list with explicit recursion fuel. -/
def decodeList {α : Type} (dec : Bitstring → Option (α × Bitstring)) :
    Nat → Bitstring → Option (List α × Bitstring)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
    match dec rest with
    | none => none
    | some (a, rest') =>
      match decodeList dec fuel rest' with
      | none => none
      | some (as, rest'') => some (a :: as, rest'')

theorem decodeList_encodeList {α : Type} (enc : α → Bitstring)
    (dec : Bitstring → Option (α × Bitstring))
    (hdec : ∀ a rest, dec (enc a ++ rest) = some (a, rest)) :
    ∀ (xs : List α) (fuel : Nat) (rest : Bitstring),
      xs.length < fuel →
      decodeList dec fuel (encodeList enc xs ++ rest) = some (xs, rest)
  | [], 0, _, h => by simp at h
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, h => by simp at h
  | a :: as, fuel + 1, rest, h => by
    have hlt : as.length < fuel := by simp at h; omega
    simp only [encodeList, List.cons_append, List.append_assoc, decodeList, hdec]
    rw [decodeList_encodeList enc dec hdec as fuel rest hlt]

/-- Prefix-free binary encoding of a clause. -/
def encodeClause (c : Clause) : Bitstring :=
  encodeList encodeLit c

/-- Prefix-free binary encoding of a CNF formula. -/
def encodeCNF (φ : CNF) : Bitstring :=
  encodeList encodeClause φ

theorem length_encodeList_ge {α : Type} (enc : α → Bitstring) :
    ∀ xs : List α, xs.length < (encodeList enc xs).length
  | [] => by simp [encodeList]
  | a :: as => by
    have ih := length_encodeList_ge enc as
    simp only [encodeList, List.length_cons, List.length_append]
    omega

theorem decodeClause_encodeClause (c : Clause) (k : Nat) (rest : Bitstring) (hlt : c.length < k) :
    decodeList decodeLit k (encodeClause c ++ rest) = some (c, rest) :=
  decodeList_encodeList encodeLit decodeLit decodeLit_encodeLit c k rest hlt

/-- Decode a binary-encoded CNF formula (succeeds iff the entire bitstring is a valid encoding). -/
def decodeCNF (bs : Bitstring) : Option CNF :=
  match decodeList (decodeList decodeLit (bs.length + 1)) (bs.length + 1) bs with
  | some (φ, []) => some φ
  | _ => none

theorem decodeCNF_encodeCNF (φ : CNF) :
    decodeCNF (encodeCNF φ) = some φ := by
  unfold decodeCNF encodeCNF
  have hstep :
      ∀ (ds : CNF) (k f : Nat) (r : Bitstring),
        (∀ d ∈ ds, d.length < k) →
        ds.length < f →
        decodeList (decodeList decodeLit k) f (encodeList encodeClause ds ++ r) =
          some (ds, r) := by
    intro ds k f r hds hf
    induction ds generalizing f r with
    | nil =>
      cases f with
      | zero => simp at hf
      | succ _ => rfl
    | cons d ds' ihd =>
      cases f with
      | zero => simp at hf
      | succ f' =>
        have hd_lt : d.length < k := hds d (by simp)
        simp only [encodeList, List.cons_append, List.append_assoc, decodeList]
        rw [decodeClause_encodeClause d k _ hd_lt]
        dsimp only
        rw [ihd f' r (fun x hx => hds x (by simp [hx])) (by simp at hf; omega)]
  have hclauses_lt : ∀ c ∈ φ, c.length < (encodeList encodeClause φ).length + 1 := by
    intro c hc
    have h1 : c.length < (encodeClause c).length := length_encodeList_ge encodeLit c
    have h2 : (encodeClause c).length ≤ (encodeList encodeClause φ).length := by
      clear h1 hstep
      induction φ with
      | nil => cases hc
      | cons x xs ih =>
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · simp only [encodeList, List.length_cons, List.length_append]
          omega
        · have := ih hmem
          simp only [encodeList, List.length_cons, List.length_append]
          omega
    omega
  have hphi_lt : φ.length < (encodeList encodeClause φ).length + 1 := by
    have := length_encodeList_ge encodeClause φ
    omega
  have hres := hstep φ ((encodeList encodeClause φ).length + 1) ((encodeList encodeClause φ).length + 1) [] hclauses_lt hphi_lt
  simp only [List.append_nil] at hres
  rw [hres]

theorem encodeCNF_injective {φ₁ φ₂ : CNF} (h : encodeCNF φ₁ = encodeCNF φ₂) :
    φ₁ = φ₂ := by
  have h1 := decodeCNF_encodeCNF φ₁
  have h2 := decodeCNF_encodeCNF φ₂
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- The **3-SAT** decision language over `{0, 1}*`. -/
def ThreeSATLang : DecisionLanguage :=
  fun x => ∃ φ : CNF, encodeCNF φ = x ∧ Satisfiable3CNF φ

/-! ## Concrete Satisfiable & Unsatisfiable Examples -/

/-- Satisfiable 3-CNF example: `(x₀ ∨ ¬x₁ ∨ x₂) ∧ (¬x₀ ∨ x₁)`. -/
def sampleSat3CNF : CNF :=
  [ [Literal.mk 0 false, Literal.mk 1 true, Literal.mk 2 false],
    [Literal.mk 0 true, Literal.mk 1 false] ]

theorem sampleSat3CNF_in_ThreeSATLang : ThreeSATLang (encodeCNF sampleSat3CNF) := by
  refine ⟨sampleSat3CNF, rfl, ?_, ?_⟩
  · intro c hc
    simp only [sampleSat3CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · refine ⟨fun _ => true, ?_⟩
    decide

/-- Unsatisfiable 2-CNF (hence 3-CNF) example: `(x₀) ∧ (¬x₀)`. -/
def sampleUnsat3CNF : CNF :=
  [ [Literal.mk 0 false], [Literal.mk 0 true] ]

theorem sampleUnsat3CNF_not_in_ThreeSATLang : ¬ ThreeSATLang (encodeCNF sampleUnsat3CNF) := by
  rintro ⟨φ, henc, _, ⟨a, ha⟩⟩
  have hφ : φ = sampleUnsat3CNF := encodeCNF_injective henc
  subst hφ
  cases h0 : a 0 <;> simp [sampleUnsat3CNF, evalCNF, evalClause, evalLit, h0] at ha

end Theory.Ground.SAT
