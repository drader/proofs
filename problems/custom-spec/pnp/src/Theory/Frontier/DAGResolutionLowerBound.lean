import Core.Defs
import Theory.Ground.SAT
import Theory.Frontier.ResolutionPHP
import Theory.Frontier.BSWWidthSize

/-!
# Frontier — Proof Complexity: Unconditional Exponential Lower Bounds for General (DAG) Resolution

Milestone 7d closes the Proof Complexity chain end-to-end by combining **Tseitin formulas
on expander graphs** with the **Ben-Sasson–Wigderson (2001) Size–Width Trade-off**
(`Theory.Frontier.BSWWidthSize`) in pure core Lean 4 (zero Mathlib imports):

1. **Finite Simple Graphs & Tseitin Formulas (`FinGraph`, `parityCNF`, `tseitinCNF`):**
   - `FinGraph`: finite loopless graphs whose edge indices `0 .. m-1` serve as SAT variables.
   - `parityCNF es target`: exact recursive CNF encoding of `xorAssign a es = target`
     with clause width `≤ es.length`.
   - `tseitinCNF G σ`: Tseitin formula enforcing `xorAssign a (incidentEdges G v) = σ v`
     at every vertex `v < G.numVerts`.
   - `tseitinCNF_unsat`: every odd-charge Tseitin formula is unsatisfiable (mod-2 handshaking).
2. **Ben-Sasson–Wigderson (2001) Tseitin Width Lower Bound (`tseitin_dag_width_lower_bound`):**
   - Single-edge flipping (`flipEdge`) proves that for any connected graph `G`, every proper
     vertex subset `S ⊊ V` admits a satisfying assignment (`satSubset_of_proper`).
   - Using the subadditive semantic witness measure `μ(C) = min { |S| : Tseitin(S) ⊨ C }`,
     every DAG Resolution refutation of `tseitinCNF G σ` contains a clause `C` with
     `n / 3 < μ(C) ≤ 2 * (n / 3)`, and minimality forces every edge in `∂(S)` to appear in `C`.
   - Conclusion: `e ≤ π.width` whenever `G` has edge-expansion `≥ e` on `(n/3, 2*(n/3)]`.
3. **End-to-End Exponential Lower Bounds for General DAG & Tree-Like Resolution:**
   - `tseitin_dag_exp_lower_bound`: plugs `tseitin_dag_width_lower_bound` into
     `bsw_dag_exp_lower_bound` to yield `2 ^ q ≤ π.size` for any expanding graph `G`.
   - `tseitin_tree_exp_lower_bound`: plugs `tseitin_dag_width_lower_bound` into
     `bsw_tree_size_lower_bound` to yield `2 ^ d ≤ π.leaves`.
4. **Concrete Zero-Hypothesis Unconditional Instantiation (`completeGraph n`):**
   - Explicit complete graph `completeGraph n` (`n ≥ 21`) with proved connectivity,
     degree bound `≤ n`, edge count `2 * m = n * (n - 1)`, and quadratic edge expansion
     `(n / 3) ^ 2 ≤ |∂(S)|`.
   - `completeGraph_tseitin_dag_exp_lower_bound`: unconditionally proves
     `2 ^ ((n / 3) ^ 2 / 52) ≤ π.size` for every General DAG Resolution refutation `π`
     of `tseitinCNF (completeGraph n) singleOddCharge`.

Pure core Lean 4 (no Mathlib imports), zero custom axioms.
-/

namespace Theory.Frontier.DAGResolutionLowerBound

open Core.Defs
open Theory.Ground.SAT
open Theory.Frontier.ResolutionPHP
open Theory.Frontier.BSWWidthSize

/-! ## Section 1: Finite Simple Graphs, Parity CNF & Tseitin Formulas -/

/-- A finite loopless graph on vertices `0, ..., numVerts - 1`, whose edge indices
`0, ..., edges.length - 1` serve as propositional variables. -/
structure FinGraph where
  numVerts : Nat
  edges : List (Nat × Nat)
  valid : ∀ e ∈ edges, e.1 < numVerts ∧ e.2 < numVerts ∧ e.1 ≠ e.2

/-- Edge indices incident to vertex `v`. -/
def incidentEdges (G : FinGraph) (v : Nat) : List Nat :=
  (List.range G.edges.length).filter (fun i =>
    match G.edges[i]? with
    | some (u, w) => decide (u = v ∨ w = v)
    | none => false)

private theorem nodup_filter' {α : Type} {xs : List α} (p : α → Bool) (hnd : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    exact hnd.1 ((hinj b a hba) ▸ hb)

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem incidentEdges_nodup (G : FinGraph) (v : Nat) : (incidentEdges G v).Nodup :=
  nodup_filter' _ List.nodup_range

theorem mem_incidentEdges_iff (G : FinGraph) (v i : Nat) :
    i ∈ incidentEdges G v ↔
      i < G.edges.length ∧
      ∃ u w, G.edges[i]? = some (u, w) ∧ (u = v ∨ w = v) := by
  unfold incidentEdges
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hmatch⟩
    refine ⟨hlt, ?_⟩
    cases he : G.edges[i]? with
    | none => simp [he] at hmatch
    | some p =>
      rcases p with ⟨u, w⟩
      simp [he] at hmatch
      exact ⟨u, w, rfl, hmatch⟩
  · rintro ⟨hlt, u, w, he, hor⟩
    refine ⟨hlt, ?_⟩
    simp [he, hor]

/-- Parity (XOR) of assignment `a` on a list of variables `es`. -/
def xorAssign (a : Assignment) : List Nat → Bool
  | [] => false
  | i :: is => xor (a i) (xorAssign a is)

/-- Exact CNF encoding of `xorAssign a es = target`. -/
def parityCNF : List Nat → Bool → CNF
  | [], false => []
  | [], true => [[]]
  | i :: is, target =>
    (parityCNF is target).map (fun c => ⟨i, false⟩ :: c) ++
    (parityCNF is !target).map (fun c => ⟨i, true⟩ :: c)

private theorem evalCNF_append (φ₁ φ₂ : CNF) (a : Assignment) :
    evalCNF (φ₁ ++ φ₂) a = (evalCNF φ₁ a && evalCNF φ₂ a) := by
  induction φ₁ with
  | nil => simp [evalCNF]
  | cons c cs ih => simp [evalCNF, ih, Bool.and_assoc]

private theorem evalCNF_map_cons_true (l : Literal) (φ : CNF) (a : Assignment)
    (hl : evalLit l a = true) :
    evalCNF (φ.map (fun c => l :: c)) a = true := by
  induction φ with
  | nil => rfl
  | cons c cs ih => simp [evalCNF, evalClause, hl, ih]

private theorem evalCNF_map_cons_false (l : Literal) (φ : CNF) (a : Assignment)
    (hl : evalLit l a = false) :
    evalCNF (φ.map (fun c => l :: c)) a = evalCNF φ a := by
  induction φ with
  | nil => rfl
  | cons c cs ih => simp [evalCNF, evalClause, hl, ih]

/-- Correctness of `parityCNF`: satisfied iff `xorAssign a es = target`. -/
theorem evalCNF_parityCNF (es : List Nat) (target : Bool) (a : Assignment) :
    evalCNF (parityCNF es target) a = true ↔ xorAssign a es = target := by
  induction es generalizing target with
  | nil =>
    cases target <;> simp [parityCNF, evalCNF, evalClause, xorAssign]
  | cons i is ih =>
    simp only [parityCNF, evalCNF_append, Bool.and_eq_true, xorAssign]
    cases hai : a i with
    | false =>
      have ht : evalLit ⟨i, true⟩ a = true := by simp [evalLit, hai]
      have hf : evalLit ⟨i, false⟩ a = false := by simp [evalLit, hai]
      rw [evalCNF_map_cons_false _ _ _ hf, evalCNF_map_cons_true _ _ _ ht]
      simp [ih target]
    | true =>
      have ht : evalLit ⟨i, false⟩ a = true := by simp [evalLit, hai]
      have hf : evalLit ⟨i, true⟩ a = false := by simp [evalLit, hai]
      rw [evalCNF_map_cons_true _ _ _ ht, evalCNF_map_cons_false _ _ _ hf]
      simp [ih (!target)]

theorem parityCNF_width_le (es : List Nat) (target : Bool) :
    cnfWidth (parityCNF es target) ≤ es.length := by
  induction es generalizing target with
  | nil =>
    cases target <;> simp [parityCNF, cnfWidth_nil, cnfWidth_cons, clauseWidth_nil]
  | cons i is ih =>
    simp only [parityCNF, cnfWidth_append, List.length_cons]
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · rw [cnfWidth_le_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      have h1 := clauseWidth_cons_le ⟨i, false⟩ c₀
      have h2 := Nat.le_trans (clauseWidth_le_cnfWidth hc₀) (ih target)
      omega
    · rw [cnfWidth_le_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      have h1 := clauseWidth_cons_le ⟨i, true⟩ c₀
      have h2 := Nat.le_trans (clauseWidth_le_cnfWidth hc₀) (ih (!target))
      omega

theorem parityCNF_vars_mem (es : List Nat) (target : Bool) :
    ∀ c ∈ parityCNF es target, ∀ l ∈ c, l.var ∈ es := by
  induction es generalizing target with
  | nil =>
    cases target with
    | false => intro c hc; cases hc
    | true =>
      intro c hc l hl
      simp only [parityCNF, List.mem_singleton] at hc
      subst hc; cases hl
  | cons i is ih =>
    intro c hc l hl
    simp only [parityCNF, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
    · rcases List.mem_cons.mp hl with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih target c₀ hc₀ l hmem)
    · rcases List.mem_cons.mp hl with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (!target) c₀ hc₀ l hmem)

/-- Tseitin CNF formula of graph `G` with vertex parity charge `σ`. -/
def tseitinCNF (G : FinGraph) (σ : Nat → Bool) : CNF :=
  (List.range G.numVerts).flatMap (fun v => parityCNF (incidentEdges G v) (σ v))

theorem evalCNF_tseitinCNF (G : FinGraph) (σ : Nat → Bool) (a : Assignment) :
    evalCNF (tseitinCNF G σ) a = true ↔
      ∀ v < G.numVerts, xorAssign a (incidentEdges G v) = σ v := by
  rw [evalCNF_eq_true_iff]
  unfold tseitinCNF
  constructor
  · intro h v hv
    rw [← evalCNF_parityCNF, evalCNF_eq_true_iff]
    intro c hc
    exact h c (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hc⟩)
  · intro h c hc
    rcases List.mem_flatMap.mp hc with ⟨v, hv, hc'⟩
    have hsat := (evalCNF_parityCNF (incidentEdges G v) (σ v) a).mpr (h v (List.mem_range.mp hv))
    exact (evalCNF_eq_true_iff _ a).mp hsat c hc'

theorem tseitinCNF_width_le (G : FinGraph) (σ : Nat → Bool) (Δ : Nat)
    (hdeg : ∀ v < G.numVerts, (incidentEdges G v).length ≤ Δ) :
    cnfWidth (tseitinCNF G σ) ≤ Δ := by
  rw [cnfWidth_le_iff]
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨v, hv, hc'⟩
  have h1 := clauseWidth_le_cnfWidth hc'
  have h2 := parityCNF_width_le (incidentEdges G v) (σ v)
  have h3 := hdeg v (List.mem_range.mp hv)
  omega

theorem tseitinCNF_vars_lt (G : FinGraph) (σ : Nat → Bool) :
    ∀ c ∈ tseitinCNF G σ, ∀ l ∈ c, l.var < G.edges.length := by
  intro c hc l hl
  rcases List.mem_flatMap.mp hc with ⟨v, _, hc'⟩
  have hin := parityCNF_vars_mem (incidentEdges G v) (σ v) c hc' l hl
  exact ((mem_incidentEdges_iff G v l.var).mp hin).1

/-! ## Section 2: Mod-2 Handshaking & Unsatisfiability of Odd-Charge Tseitin Formulas -/

/-- Fold XOR of `f` over a list `xs`. -/
def xorOver (xs : List Nat) (f : Nat → Bool) : Bool :=
  xs.foldl (fun acc x => xor acc (f x)) false

private theorem xorOver_init (xs : List Nat) (f : Nat → Bool) (b : Bool) :
    xs.foldl (fun acc x => xor acc (f x)) b = xor b (xorOver xs f) := by
  induction xs generalizing b with
  | nil => simp [xorOver]
  | cons x xs ih =>
    unfold xorOver at ih ⊢
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b (f x)), ih (f x), Bool.xor_assoc]

private theorem xorOver_cons (x : Nat) (xs : List Nat) (f : Nat → Bool) :
    xorOver (x :: xs) f = xor (f x) (xorOver xs f) := by
  unfold xorOver
  simp only [List.foldl_cons, Bool.false_xor]
  exact xorOver_init xs f (f x)

private theorem xorOver_congr {xs : List Nat} {f g : Nat → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xorOver xs f = xorOver xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [xorOver_cons, xorOver_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem xorOver_xor (xs : List Nat) (f g : Nat → Bool) :
    xorOver xs (fun x => xor (f x) (g x)) = xor (xorOver xs f) (xorOver xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [xorOver_cons, xorOver_cons, xorOver_cons, ih]
    cases f x <;> cases g x <;> cases xorOver xs f <;> cases xorOver xs g <;> rfl

private theorem xorOver_false (xs : List Nat) : xorOver xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [xorOver_cons, Bool.false_xor, ih]

private theorem xorOver_swap (xs ys : List Nat) (f : Nat → Nat → Bool) :
    xorOver xs (fun x => xorOver ys (fun y => f x y)) =
    xorOver ys (fun y => xorOver xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have hnil : ∀ y, xorOver [] (fun x => f x y) = false := fun _ => rfl
    rw [xorOver_congr (fun y _ => hnil y)]
    exact (xorOver_false ys).symm
  | cons x xs ih =>
    rw [xorOver_cons, ih]
    symm
    have hcongr : xorOver ys (fun y => xorOver (x :: xs) (fun x' => f x' y)) =
        xorOver ys (fun y => xor (f x y) (xorOver xs (fun x' => f x' y))) :=
      xorOver_congr (fun y _ => xorOver_cons x xs (fun x' => f x' y))
    rw [hcongr, xorOver_xor]

private theorem xorAssign_eq_xorOver_filter (a : Assignment) (xs : List Nat) (p : Nat → Bool) :
    xorAssign a (xs.filter p) = xorOver xs (fun i => if p i then a i else false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [xorOver_cons]
    cases hp : p x <;> simp [hp, xorAssign, ih]

private theorem xorOver_singleton (xs : List Nat) (hnd : xs.Nodup) (u : Nat) (hu : u ∈ xs)
    (b : Bool) :
    xorOver xs (fun v => if v = u then b else false) = b := by
  induction xs with
  | nil => cases hu
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [xorOver_cons]
    rcases List.mem_cons.mp hu with rfl | hmem
    · simp only [↓reduceIte]
      have hzero : xorOver xs (fun v => if v = u then b else false) = false := by
        rw [xorOver_congr (g := fun _ => false) (fun v hv => by
          have hne : v ≠ u := fun h => hnd.1 (h ▸ hv)
          simp [hne])]
        exact xorOver_false xs
      rw [hzero, Bool.xor_false]
    · have hne : x ≠ u := fun h => hnd.1 (h ▸ hmem)
      simp only [hne, ↓reduceIte, Bool.false_xor]
      exact ih hnd.2 hmem

private theorem xorOver_pair_eq_false (xs : List Nat) (hnd : xs.Nodup) {u w : Nat}
    (hu : u ∈ xs) (hw : w ∈ xs) (hne : u ≠ w) (b : Bool) :
    xorOver xs (fun v => if u = v ∨ w = v then b else false) = false := by
  have hsplit : ∀ v : Nat,
      (if u = v ∨ w = v then b else false) =
      xor (if v = u then b else false) (if v = w then b else false) := by
    intro v
    by_cases hvu : v = u
    · subst hvu
      have hvw : ¬ (v = w) := hne
      have hwu : ¬ (w = v) := fun h => hne h.symm
      simp [hvw, hwu]
    · have huv : ¬ (u = v) := fun h => hvu h.symm
      by_cases hvw : v = w
      · subst hvw; simp [huv, hvu]
      · have hwv : ¬ (w = v) := fun h => hvw h.symm
        simp [huv, hvu, hwv, hvw]
  rw [xorOver_congr (fun v _ => hsplit v), xorOver_xor,
    xorOver_singleton xs hnd u hu b, xorOver_singleton xs hnd w hw b]
  cases b <;> rfl

/-- Total parity charge of `σ` over vertices `0, ..., n - 1`. -/
def totalCharge (σ : Nat → Bool) (n : Nat) : Bool :=
  xorOver (List.range n) σ

/-- Standard odd charge: `σ 0 = true` and `σ v = false` for `v > 0`. -/
def singleOddCharge : Nat → Bool
  | 0 => true
  | _ + 1 => false

theorem totalCharge_singleOddCharge {n : Nat} (hn : 1 ≤ n) :
    totalCharge singleOddCharge n = true := by
  unfold totalCharge
  have h0 : 0 ∈ List.range n := List.mem_range.mpr (by omega)
  have heq : ∀ v ∈ List.range n, singleOddCharge v = if v = 0 then true else false := by
    intro v _
    cases v <;> rfl
  rw [xorOver_congr heq]
  exact xorOver_singleton (List.range n) List.nodup_range 0 h0 true

/-- **Mod-2 Handshaking / Unsatisfiability of Odd-Charge Tseitin Formulas:**
If `totalCharge σ G.numVerts = true`, then `tseitinCNF G σ` is unsatisfiable. -/
theorem tseitinCNF_unsat (G : FinGraph) (σ : Nat → Bool)
    (hodd : totalCharge σ G.numVerts = true) :
    ¬ Satisfiable (tseitinCNF G σ) := by
  rintro ⟨a, ha⟩
  have hsat := (evalCNF_tseitinCNF G σ a).mp ha
  have hsum : xorOver (List.range G.numVerts) (fun v => xorAssign a (incidentEdges G v)) =
      totalCharge σ G.numVerts :=
    xorOver_congr (fun v hv => hsat v (List.mem_range.mp hv))
  have hzero : xorOver (List.range G.numVerts) (fun v => xorAssign a (incidentEdges G v)) = false := by
    have hrew : xorOver (List.range G.numVerts) (fun v => xorAssign a (incidentEdges G v)) =
        xorOver (List.range G.numVerts) (fun v =>
          xorOver (List.range G.edges.length) (fun i =>
            if (match G.edges[i]? with | some (u, w) => decide (u = v ∨ w = v) | none => false)
            then a i else false)) :=
      xorOver_congr (fun v _ => xorAssign_eq_xorOver_filter a (List.range G.edges.length) _)
    rw [hrew, xorOver_swap]
    rw [xorOver_congr (g := fun _ => false)]
    · exact xorOver_false _
    · intro i hi
      have hlt : i < G.edges.length := List.mem_range.mp hi
      have he_eq : G.edges[i]? = some (G.edges[i]'hlt) := List.getElem?_eq_getElem hlt
      rcases hp : G.edges[i]'hlt with ⟨u, w⟩
      have hmem : (u, w) ∈ G.edges := hp ▸ List.getElem_mem hlt
      obtain ⟨hu, hw, hne⟩ := G.valid (u, w) hmem
      have hinner : ∀ v ∈ List.range G.numVerts,
          (if (match G.edges[i]? with | some (u', w') => decide (u' = v ∨ w' = v) | none => false)
           then a i else false) =
          (if u = v ∨ w = v then a i else false) := by
        intro v _
        rw [he_eq, hp]
        simp
      rw [xorOver_congr hinner]
      exact xorOver_pair_eq_false (List.range G.numVerts) List.nodup_range
        (List.mem_range.mpr hu) (List.mem_range.mpr hw) hne (a i)
  rw [hsum, hodd] at hzero
  cases hzero

/-! ## Section 3: Boundary Edges, Single-Edge Flip & Proper-Subset Satisfiability -/

/-- Cardinality of vertex subset `S : Nat → Bool` within `0, ..., n - 1`. -/
def vertCard (n : Nat) (S : Nat → Bool) : Nat :=
  ((List.range n).filter S).length

/-- Boundary edges `∂(S)` with one endpoint in `S` and one endpoint outside `S`. -/
def boundaryEdges (G : FinGraph) (S : Nat → Bool) : List Nat :=
  (List.range G.edges.length).filter (fun i =>
    match G.edges[i]? with
    | some (u, w) => xor (S u) (S w)
    | none => false)

theorem boundaryEdges_nodup (G : FinGraph) (S : Nat → Bool) : (boundaryEdges G S).Nodup :=
  nodup_filter' _ List.nodup_range

/-- Graph connectivity expressed via non-empty edge boundary for every non-empty proper subset. -/
def IsConnected (G : FinGraph) : Prop :=
  ∀ S : Nat → Bool, 0 < vertCard G.numVerts S → vertCard G.numVerts S < G.numVerts →
    0 < (boundaryEdges G S).length

/-- Assignment `a` satisfies the Tseitin parity constraints on every vertex in `S`. -/
def SatSubset (G : FinGraph) (σ : Nat → Bool) (S : Nat → Bool) (a : Assignment) : Prop :=
  ∀ v < G.numVerts, S v = true → xorAssign a (incidentEdges G v) = σ v

/-- Flip the truth value of a single edge variable `e`. -/
def flipEdge (a : Assignment) (e : Nat) : Assignment :=
  fun i => if i = e then !(a i) else a i

private theorem xorAssign_flip_not_mem (a : Assignment) (e : Nat) (es : List Nat) (hnot : e ∉ es) :
    xorAssign (flipEdge a e) es = xorAssign a es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ e := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : e ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
    simp only [xorAssign, flipEdge, hne, ↓reduceIte, ih hnot']

private theorem xorAssign_flip_mem (a : Assignment) (e : Nat) (es : List Nat)
    (hnd : es.Nodup) (hmem : e ∈ es) :
    xorAssign (flipEdge a e) es = !(xorAssign a es) := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [xorAssign, flipEdge, ↓reduceIte, xorAssign_flip_not_mem a e xs hnd.1]
      cases a e <;> cases xorAssign a xs <;> rfl
    · have hne : x ≠ e := fun h => hnd.1 (h ▸ htail)
      simp only [xorAssign, flipEdge, hne, ↓reduceIte, ih hnd.2 htail]
      cases a x <;> cases xorAssign a xs <;> rfl

private theorem evalClause_flip_not_mem (c : Clause) (a : Assignment) (e : Nat)
    (hno : ∀ l ∈ c, l.var ≠ e) :
    evalClause c (flipEdge a e) = evalClause c a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have hne : l.var ≠ e := hno l List.mem_cons_self
    have hlit : evalLit l (flipEdge a e) = evalLit l a := by
      cases l with
      | mk v b => simp [evalLit, flipEdge, hne]
    simp only [evalClause, hlit, ih (fun x hx => hno x (List.mem_cons_of_mem _ hx))]

private theorem vertCard_remove (n : Nat) (S : Nat → Bool) (v₀ : Nat)
    (hv₀ : v₀ < n) (hSv₀ : S v₀ = true) :
    vertCard n (fun v => if v = v₀ then false else S v) + 1 = vertCard n S := by
  unfold vertCard
  have hnd : (List.range n).Nodup := List.nodup_range
  have hmem : v₀ ∈ List.range n := List.mem_range.mpr hv₀
  generalize List.range n = xs at hnd hmem ⊢
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hfilt : xs.filter (fun v => if v = v₀ then false else S v) = xs.filter S := by
        apply List.filter_congr
        intro y hy
        have hne : y ≠ v₀ := fun h => hnd.1 (h ▸ hy)
        simp [hne]
      simp only [List.filter_cons, hSv₀, ↓reduceIte, Bool.false_eq_true, List.length_cons, hfilt]
    · have hne : x ≠ v₀ := fun h => hnd.1 (h ▸ htail)
      have hih := ih hnd.2 htail
      cases hSx : S x with
      | false =>
        simp only [List.filter_cons, hne, ↓reduceIte, hSx, Bool.false_eq_true]
        exact hih
      | true =>
        simp only [List.filter_cons, hne, ↓reduceIte, hSx, List.length_cons]
        omega

private theorem vertCard_union_le (n : Nat) (S₁ S₂ : Nat → Bool) :
    vertCard n (fun v => S₁ v || S₂ v) ≤ vertCard n S₁ + vertCard n S₂ := by
  unfold vertCard
  generalize List.range n = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h1 : S₁ x <;> cases h2 : S₂ x <;> simp [h1, h2] <;> omega

private theorem vertCard_singleton (n v₀ : Nat) (hv₀ : v₀ < n) :
    vertCard n (fun v => decide (v = v₀)) = 1 := by
  unfold vertCard
  have hnd : (List.range n).Nodup := List.nodup_range
  have hmem : v₀ ∈ List.range n := List.mem_range.mpr hv₀
  generalize List.range n = xs at hnd hmem ⊢
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hnil : xs.filter (fun v => decide (v = v₀)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [show y ≠ v₀ from fun h => hnd.1 (h ▸ hy)]
      simp only [List.filter_cons, decide_true, ↓reduceIte, hnil, List.length_cons, List.length_nil]
    · have hne : x ≠ v₀ := fun h => hnd.1 (h ▸ htail)
      simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 htail

private theorem vertCard_all (n : Nat) : vertCard n (fun _ => true) = n := by
  unfold vertCard
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]

private theorem satSubset_flip_boundary (G : FinGraph) (σ : Nat → Bool)
    (S : Nat → Bool) (e u w : Nat) (hlt : e < G.edges.length)
    (he : G.edges[e]? = some (u, w)) (huS : S u = true) (hwS : S w = false)
    (a : Assignment)
    (hS' : SatSubset G σ (fun v => if v = u then false else S v) a) :
    ∃ a' : Assignment, SatSubset G σ S a' ∧ (a' = a ∨ a' = flipEdge a e) := by
  have hmem_u : e ∈ incidentEdges G u :=
    (mem_incidentEdges_iff G u e).mpr ⟨hlt, u, w, he, Or.inl rfl⟩
  by_cases hsat_u : xorAssign a (incidentEdges G u) = σ u
  · refine ⟨a, ?_, Or.inl rfl⟩
    intro v hv hSv
    by_cases hvu : v = u
    · subst hvu; exact hsat_u
    · exact hS' v hv (by simp [hvu, hSv])
  · refine ⟨flipEdge a e, ?_, Or.inr rfl⟩
    intro v hv hSv
    by_cases hvu : v = u
    · subst hvu
      rw [xorAssign_flip_mem a e (incidentEdges G v) (incidentEdges_nodup G v) hmem_u]
      cases hx : xorAssign a (incidentEdges G v) <;> cases hσ : σ v <;> simp_all
    · have hvw : v ≠ w := fun h => by subst h; simp [hwS] at hSv
      have hnot_in : e ∉ incidentEdges G v := by
        intro hin
        obtain ⟨_, u', w', he', hor⟩ := (mem_incidentEdges_iff G v e).mp hin
        rw [he] at he'
        injection he' with hpair
        rcases hor with rfl | rfl
        · exact hvu (congrArg Prod.fst hpair).symm
        · exact hvw (congrArg Prod.snd hpair).symm
      rw [xorAssign_flip_not_mem a e (incidentEdges G v) hnot_in]
      exact hS' v hv (by simp [hvu, hSv])

/-- **Proper-Subset Satisfiability:** In any connected graph `G`, every proper vertex subset
`S` (`vertCard G.numVerts S < G.numVerts`) admits an assignment satisfying `SatSubset G σ S`. -/
theorem satSubset_of_proper (G : FinGraph) (σ : Nat → Bool) (hconn : IsConnected G) :
    ∀ (k : Nat) (S : Nat → Bool), vertCard G.numVerts S = k → k < G.numVerts →
      ∃ a : Assignment, SatSubset G σ S a
  | 0, S, hcard, _ => by
    refine ⟨fun _ => false, fun v hv hSv => ?_⟩
    exfalso
    have hmem : v ∈ (List.range G.numVerts).filter S :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hv, hSv⟩
    have hpos : 0 < vertCard G.numVerts S := List.length_pos_of_mem hmem
    omega
  | k + 1, S, hcard, hlt => by
    have hbd_pos : 0 < (boundaryEdges G S).length := hconn S (by omega) (by omega)
    cases hbd : boundaryEdges G S with
    | nil => simp [hbd] at hbd_pos
    | cons e es =>
      have he_mem : e ∈ boundaryEdges G S := hbd ▸ List.mem_cons_self
      unfold boundaryEdges at he_mem
      have hf := List.mem_filter.mp he_mem
      have he_lt : e < G.edges.length := List.mem_range.mp hf.1
      have he_eq : G.edges[e]? = some (G.edges[e]'he_lt) := List.getElem?_eq_getElem he_lt
      rcases hp : G.edges[e]'he_lt with ⟨u, w⟩
      have hvalid := G.valid (u, w) (hp ▸ List.getElem_mem he_lt)
      have hxor : xor (S u) (S w) = true := by
        have h2 := hf.2
        rw [he_eq, hp] at h2
        exact h2
      cases hSu : S u with
      | true =>
        have hSw : S w = false := by cases hSw' : S w <;> simp_all
        let S' := fun v => if v = u then false else S v
        have hcard' : vertCard G.numVerts S' = k := by
          dsimp only [S']
          have := vertCard_remove G.numVerts S u hvalid.1 hSu
          omega
        obtain ⟨a, ha⟩ := satSubset_of_proper G σ hconn k S' hcard' (by omega)
        obtain ⟨a', ha', _⟩ := satSubset_flip_boundary G σ S e u w he_lt
          (by rw [he_eq, hp]) hSu hSw a ha
        exact ⟨a', ha'⟩
      | false =>
        have hSw : S w = true := by cases hSw' : S w <;> simp_all
        let S' := fun v => if v = w then false else S v
        have hcard' : vertCard G.numVerts S' = k := by
          dsimp only [S']
          have := vertCard_remove G.numVerts S w hvalid.2.1 hSw
          omega
        obtain ⟨a, ha⟩ := satSubset_of_proper G σ hconn k S' hcard' (by omega)
        have hmem_w : e ∈ incidentEdges G w :=
          (mem_incidentEdges_iff G w e).mpr ⟨he_lt, u, w, by rw [he_eq, hp], Or.inr rfl⟩
        by_cases hsat_w : xorAssign a (incidentEdges G w) = σ w
        · refine ⟨a, fun v hv hSv => ?_⟩
          by_cases hvw : v = w
          · subst hvw; exact hsat_w
          · exact ha v hv (by dsimp only [S']; simp [hvw, hSv])
        · refine ⟨flipEdge a e, fun v hv hSv => ?_⟩
          by_cases hvw : v = w
          · subst hvw
            rw [xorAssign_flip_mem a e (incidentEdges G v) (incidentEdges_nodup G v) hmem_w]
            cases hx : xorAssign a (incidentEdges G v) <;> cases hσ : σ v <;> simp_all
          · have hvu : v ≠ u := fun h => by subst h; simp [hSu] at hSv
            have hnot_in : e ∉ incidentEdges G v := by
              intro hin
              obtain ⟨_, u', w', he', hor⟩ := (mem_incidentEdges_iff G v e).mp hin
              rw [he_eq, hp] at he'
              injection he' with hpair
              rcases hor with rfl | rfl
              · exact hvu (congrArg Prod.fst hpair).symm
              · exact hvw (congrArg Prod.snd hpair).symm
            rw [xorAssign_flip_not_mem a e (incidentEdges G v) hnot_in]
            exact ha v hv (by dsimp only [S']; simp [hvw, hSv])

/-! ## Section 4: BSW (2001) Tseitin Width Lower Bound & Exponential DAG Size Lower Bound -/

/-- Semantic implication of clause `c` by the Tseitin constraints on vertex subset `S`. -/
def ImpliesClause (G : FinGraph) (σ : Nat → Bool) (S : Nat → Bool) (c : Clause) : Prop :=
  ∀ a : Assignment, SatSubset G σ S a → evalClause c a = true

/-- Clause `c` is semantically implied by a vertex subset of size `≤ k`. -/
def HasWitness (G : FinGraph) (σ : Nat → Bool) (c : Clause) (k : Nat) : Prop :=
  ∃ S : Nat → Bool, vertCard G.numVerts S ≤ k ∧ ImpliesClause G σ S c

private theorem hasWitness_mono {G : FinGraph} {σ : Nat → Bool} {c : Clause} {k₁ k₂ : Nat}
    (h : HasWitness G σ c k₁) (hle : k₁ ≤ k₂) : HasWitness G σ c k₂ :=
  let ⟨S, hS, himp⟩ := h
  ⟨S, Nat.le_trans hS hle, himp⟩

private theorem hasWitness_axiom (G : FinGraph) (σ : Nat → Bool) {c : Clause}
    (hc : c ∈ tseitinCNF G σ) : HasWitness G σ c 1 := by
  rcases List.mem_flatMap.mp hc with ⟨v, hv, hc'⟩
  have hvlt : v < G.numVerts := List.mem_range.mp hv
  refine ⟨fun u => decide (u = v), ?_, ?_⟩
  · rw [vertCard_singleton G.numVerts v hvlt]; exact Nat.le_refl 1
  · intro a ha
    have hxv : xorAssign a (incidentEdges G v) = σ v := ha v hvlt (by simp)
    have hsat := (evalCNF_parityCNF (incidentEdges G v) (σ v) a).mpr hxv
    exact (evalCNF_eq_true_iff _ a).mp hsat c hc'

private theorem evalClause_true_iff' (c : Clause) (a : Assignment) :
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

private theorem hasWitness_weaken {G : FinGraph} {σ : Nat → Bool} {c₁ c : Clause} {k : Nat}
    (h : HasWitness G σ c₁ k) (hwk : ∀ l ∈ c₁, l ∈ c) : HasWitness G σ c k := by
  obtain ⟨S, hS, himp⟩ := h
  refine ⟨S, hS, fun a ha => ?_⟩
  obtain ⟨l, hl, hev⟩ := (evalClause_true_iff' c₁ a).mp (himp a ha)
  exact (evalClause_true_iff' c a).mpr ⟨l, hwk l hl, hev⟩

private theorem hasWitness_resolve {G : FinGraph} {σ : Nat → Bool}
    {v : Nat} {c₁ c₂ c : Clause} {k₁ k₂ : Nat}
    (h₁ : HasWitness G σ c₁ k₁) (h₂ : HasWitness G σ c₂ k₂)
    (hs1 : ∀ l ∈ c₁, l = ⟨v, false⟩ ∨ l ∈ c)
    (hs2 : ∀ l ∈ c₂, l = ⟨v, true⟩ ∨ l ∈ c) :
    HasWitness G σ c (k₁ + k₂) := by
  obtain ⟨S₁, hS₁, himp₁⟩ := h₁
  obtain ⟨S₂, hS₂, himp₂⟩ := h₂
  refine ⟨fun u => S₁ u || S₂ u, ?_, ?_⟩
  · have := vertCard_union_le G.numVerts S₁ S₂
    omega
  · intro a ha
    have ha₁ : SatSubset G σ S₁ a := fun u hu h1 => ha u hu (by simp [h1])
    have ha₂ : SatSubset G σ S₂ a := fun u hu h2 => ha u hu (by simp [h2])
    cases hav : a v with
    | false =>
      obtain ⟨l, hl, hev⟩ := (evalClause_true_iff' c₁ a).mp (himp₁ a ha₁)
      rcases hs1 l hl with rfl | hmem
      · simp [evalLit, hav] at hev
      · exact (evalClause_true_iff' c a).mpr ⟨l, hmem, hev⟩
    | true =>
      obtain ⟨l, hl, hev⟩ := (evalClause_true_iff' c₂ a).mp (himp₂ a ha₂)
      rcases hs2 l hl with rfl | hmem
      · simp [evalLit, hav] at hev
      · exact (evalClause_true_iff' c a).mpr ⟨l, hmem, hev⟩

private theorem hasWitness_nil_ge (G : FinGraph) (σ : Nat → Bool) (hconn : IsConnected G)
    {k : Nat} (h : HasWitness G σ [] k) : G.numVerts ≤ k :=
  Classical.byContradiction fun hlt => by
    obtain ⟨S, hS, himp⟩ := h
    obtain ⟨a, ha⟩ := satSubset_of_proper G σ hconn (vertCard G.numVerts S) S rfl (by omega)
    have hnil := himp a ha
    simp [evalClause] at hnil

private theorem dagDer_exists_mid_clause (G : FinGraph) (σ : Nat → Bool) (T : Nat) (hT : 1 ≤ T)
    {π : List Clause} (hder : DagDer (tseitinCNF G σ) π)
    (hhigh : ∃ c ∈ π, ¬ HasWitness G σ c T) :
    ∃ c ∈ π, ¬ HasWitness G σ c T ∧ HasWitness G σ c (2 * T) := by
  induction hder with
  | nil =>
    obtain ⟨c, hc, _⟩ := hhigh
    cases hc
  | @cons c prev hstep _ ih =>
    by_cases hprev : ∃ c' ∈ prev, ¬ HasWitness G σ c' T
    · obtain ⟨c', hc', hnot, hle⟩ := ih hprev
      exact ⟨c', List.mem_cons_of_mem _ hc', hnot, hle⟩
    · have hall : ∀ c' ∈ prev, HasWitness G σ c' T := fun c' hc' =>
        Classical.byContradiction fun hnot => hprev ⟨c', hc', hnot⟩
      have hc_not : ¬ HasWitness G σ c T := by
        obtain ⟨c', hc', hnot⟩ := hhigh
        rcases List.mem_cons.mp hc' with rfl | htail
        · exact hnot
        · exact absurd (hall c' htail) hnot
      refine ⟨c, List.mem_cons_self, hc_not, ?_⟩
      rcases hstep with hax | ⟨c₁, hc₁, hwk⟩ | ⟨v, c₁, hc₁, c₂, hc₂, hs1, hs2⟩
      · exact absurd (hasWitness_mono (hasWitness_axiom G σ hax) hT) hc_not
      · exact absurd (hasWitness_weaken (hall c₁ hc₁) hwk) hc_not
      · have hres := hasWitness_resolve (hall c₁ hc₁) (hall c₂ hc₂) hs1 hs2
        exact hasWitness_mono hres (by omega)

/-- Any boundary edge of a minimum-size witness `S` for clause `c` must appear in `c`. -/
private theorem minimal_witness_boundary_in_clause (G : FinGraph) (σ : Nat → Bool)
    {c : Clause} {k : Nat} {S : Nat → Bool}
    (hcard : vertCard G.numVerts S = k)
    (himp : ImpliesClause G σ S c)
    (hmin : ∀ k' < k, ¬ HasWitness G σ c k')
    {e : Nat} (he : e ∈ boundaryEdges G S) :
    ∃ l ∈ c, l.var = e :=
  Classical.byContradiction fun hno => by
    have hno' : ∀ l ∈ c, l.var ≠ e := fun l hl heq => hno ⟨l, hl, heq⟩
    unfold boundaryEdges at he
    have hf := List.mem_filter.mp he
    have he_lt : e < G.edges.length := List.mem_range.mp hf.1
    have he_eq : G.edges[e]? = some (G.edges[e]'he_lt) := List.getElem?_eq_getElem he_lt
    rcases hp : G.edges[e]'he_lt with ⟨u, w⟩
    have hvalid := G.valid (u, w) (hp ▸ List.getElem_mem he_lt)
    have hxor : xor (S u) (S w) = true := by
      have h2 := hf.2; rw [he_eq, hp] at h2; exact h2
    have hcontra : ∀ (v_in v_out : Nat), v_in < G.numVerts → S v_in = true → S v_out = false →
        ((G.edges[e]? = some (v_in, v_out)) ∨ (G.edges[e]? = some (v_out, v_in))) → False := by
      intro v_in v_out hv_in hSin hSout hor
      let S' := fun v => if v = v_in then false else S v
      have hcard' : vertCard G.numVerts S' + 1 = k :=
        (vertCard_remove G.numVerts S v_in hv_in hSin).trans hcard
      have hnot_imp : ¬ ImpliesClause G σ S' c := fun himp' =>
        hmin (vertCard G.numVerts S') (by omega) ⟨S', Nat.le_refl _, himp'⟩
      have hex : ∃ a : Assignment, SatSubset G σ S' a ∧ evalClause c a = false :=
        Classical.byContradiction fun hnex => hnot_imp (fun a ha =>
          Classical.byContradiction fun hne => hnex ⟨a, ha, Bool.eq_false_iff.mpr hne⟩)
      obtain ⟨a, ha, hfalse⟩ := hex
      have hmem_in : e ∈ incidentEdges G v_in := by
        rcases hor with he' | he'
        · exact (mem_incidentEdges_iff G v_in e).mpr ⟨he_lt, v_in, v_out, he', Or.inl rfl⟩
        · exact (mem_incidentEdges_iff G v_in e).mpr ⟨he_lt, v_out, v_in, he', Or.inr rfl⟩
      have hnot_other : ∀ v, v ≠ v_in → S v = true → e ∉ incidentEdges G v := by
        intro v hvn hSv hin
        obtain ⟨_, u', w', he', hor'⟩ := (mem_incidentEdges_iff G v e).mp hin
        have hvout : v ≠ v_out := fun h => by subst h; simp [hSout] at hSv
        rcases hor with he0 | he0
        · rw [he0] at he'; injection he' with hpair
          rcases hor' with rfl | rfl
          · exact hvn (congrArg Prod.fst hpair).symm
          · exact hvout (congrArg Prod.snd hpair).symm
        · rw [he0] at he'; injection he' with hpair
          rcases hor' with rfl | rfl
          · exact hvout (congrArg Prod.fst hpair).symm
          · exact hvn (congrArg Prod.snd hpair).symm
      by_cases hsat_in : xorAssign a (incidentEdges G v_in) = σ v_in
      · have haS : SatSubset G σ S a := fun v hv hSv => by
          by_cases hvn : v = v_in
          · subst hvn; exact hsat_in
          · exact ha v hv (by dsimp only [S']; simp [hvn, hSv])
        have htrue := himp a haS
        rw [hfalse] at htrue; cases htrue
      · have haS' : SatSubset G σ S (flipEdge a e) := fun v hv hSv => by
          by_cases hvn : v = v_in
          · subst hvn
            rw [xorAssign_flip_mem a e (incidentEdges G v) (incidentEdges_nodup G v) hmem_in]
            cases hx : xorAssign a (incidentEdges G v) <;> cases hσ : σ v <;> simp_all
          · rw [xorAssign_flip_not_mem a e (incidentEdges G v) (hnot_other v hvn hSv)]
            exact ha v hv (by dsimp only [S']; simp [hvn, hSv])
        have htrue := himp (flipEdge a e) haS'
        rw [evalClause_flip_not_mem c a e hno', hfalse] at htrue
        cases htrue
    cases hSu : S u with
    | true =>
      have hSw : S w = false := by cases hSw' : S w <;> simp_all
      exact hcontra u w hvalid.1 hSu hSw (Or.inl (by rw [he_eq, hp]))
    | false =>
      have hSw : S w = true := by cases hSw' : S w <;> simp_all
      exact hcontra w u hvalid.2.1 hSw hSu (Or.inr (by rw [he_eq, hp]))

private theorem filter_ne_length_lt_any {α : Type} [DecidableEq α] {ys : List α} {x : α}
    (hx : x ∈ ys) :
    (ys.filter (fun y => decide (y ≠ x))).length < ys.length := by
  induction ys with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
      have hle := List.length_filter_le (fun y => !decide (y = x)) as
      omega
    · by_cases hax : a = x
      · subst hax
        simp
        have hle := List.length_filter_le (fun y => !decide (y = a)) as
        omega
      · have := ih hmem
        simp [hax]
        omega

private theorem nodup_length_le_any {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hxY : x ∈ ys := hsub x List.mem_cons_self
    let ys' := ys.filter (fun y => decide (y ≠ x))
    have hlt : ys'.length < ys.length := filter_ne_length_lt_any hxY
    have hsub' : ∀ a ∈ xs, a ∈ ys' := fun a ha =>
      List.mem_filter.mpr ⟨hsub a (List.mem_cons_of_mem _ ha),
        decide_eq_true (fun heq => hnd.1 (heq ▸ ha))⟩
    have ih := nodup_length_le_any xs ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega
termination_by xs => xs.length

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ k' < k, ¬ P k' := by
  obtain ⟨m, hm⟩ := h
  suffices ∀ n : Nat, (∃ k ≤ n, P k) → ∃ k, P k ∧ ∀ k' < k, ¬ P k' from
    this m ⟨m, Nat.le_refl m, hm⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk, hPk⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨0, hPk, fun k' hk' => by omega⟩
  | succ n' ih =>
    rintro ⟨k, hk, hPk⟩
    by_cases hex : ∃ j ≤ n', P j
    · exact ih hex
    · refine ⟨n' + 1, ?_, fun k' hk' => fun hPk' => hex ⟨k', by omega, hPk'⟩⟩
      have hkeq : k = n' + 1 := by
        by_cases hle : k ≤ n'
        · exact absurd ⟨k, hle, hPk⟩ hex
        · omega
      exact hkeq ▸ hPk

/-- **Ben-Sasson–Wigderson (2001) Tseitin Width Lower Bound:**
For any connected graph `G` with `G.numVerts ≥ 3`, odd parity charge `σ`, and edge-expansion `e`
on vertex subsets of size in `(n / 3, 2 * (n / 3)]`, every General (DAG) Resolution refutation
`π` of `tseitinCNF G σ` has width at least `e`. -/
theorem tseitin_dag_width_lower_bound (G : FinGraph) (σ : Nat → Bool)
    (hV : 3 ≤ G.numVerts) (hconn : IsConnected G)
    (e : Nat)
    (hexp : ∀ S : Nat → Bool,
      G.numVerts / 3 < vertCard G.numVerts S →
      vertCard G.numVerts S ≤ 2 * (G.numVerts / 3) →
      e ≤ (boundaryEdges G S).length)
    (π : DagResRefutation (tseitinCNF G σ)) :
    e ≤ π.width := by
  let T := G.numVerts / 3
  have hT1 : 1 ≤ T := by omega
  have hnil_high : ¬ HasWitness G σ [] T := fun hw => by
    have := hasWitness_nil_ge G σ hconn hw
    omega
  obtain ⟨c, hc_in, hc_notT, hc_le2T⟩ :=
    dagDer_exists_mid_clause G σ T hT1 π.valid ⟨[], π.refutes, hnil_high⟩
  obtain ⟨k, hk_wit, hk_min⟩ := exists_min_nat (HasWitness G σ c) ⟨2 * T, hc_le2T⟩
  have hk_gt : T < k := by
    by_cases hle : k ≤ T
    · exact absurd (hasWitness_mono hk_wit hle) hc_notT
    · omega
  have hk_le : k ≤ 2 * T := by
    by_cases hgt : 2 * T < k
    · exact absurd hc_le2T (hk_min (2 * T) hgt)
    · omega
  obtain ⟨S, hScard_le, hSimp⟩ := hk_wit
  have hScard_eq : vertCard G.numVerts S = k := by
    by_cases hlt : vertCard G.numVerts S < k
    · exact absurd ⟨S, Nat.le_refl _, hSimp⟩ (hk_min (vertCard G.numVerts S) hlt)
    · omega
  have hbd_ge : e ≤ (boundaryEdges G S).length :=
    hexp S (by omega) (by omega)
  have hbd_sub : ∀ edge ∈ boundaryEdges G S, edge ∈ (dedupClause c).map Literal.var := by
    intro edge hedge
    obtain ⟨l, hl, rfl⟩ :=
      minimal_witness_boundary_in_clause G σ hScard_eq hSimp hk_min hedge
    exact List.mem_map.mpr ⟨l, mem_dedupClause.mpr hl, rfl⟩
  have hlen : (boundaryEdges G S).length ≤ ((dedupClause c).map Literal.var).length :=
    nodup_length_le_any (boundaryEdges G S) ((dedupClause c).map Literal.var)
      (boundaryEdges_nodup G S) hbd_sub
  rw [List.length_map] at hlen
  have hw_le : clauseWidth c ≤ π.width := clauseWidth_le_cnfWidth hc_in
  unfold clauseWidth at hw_le
  omega

/-- **End-to-End General (DAG) Resolution Exponential Lower Bound for Expanding Tseitin Formulas:**
Combines `tseitin_dag_width_lower_bound` with `bsw_dag_exp_lower_bound` (Milestone 7c). -/
theorem tseitin_dag_exp_lower_bound (G : FinGraph) (σ : Nat → Bool)
    (hV : 3 ≤ G.numVerts) (hE : 1 ≤ G.edges.length) (hconn : IsConnected G)
    (Δ e k r q : Nat)
    (hdeg : ∀ v < G.numVerts, (incidentEdges G v).length ≤ Δ)
    (hexp : ∀ S : Nat → Bool,
      G.numVerts / 3 < vertCard G.numVerts S →
      vertCard G.numVerts S ≤ 2 * (G.numVerts / 3) →
      e ≤ (boundaryEdges G S).length)
    (hk : 1 ≤ k) (hkm : k < 2 * G.edges.length) (hrk : 2 * G.edges.length ≤ r * k)
    (hgap : max Δ k + q * r < e)
    (π : DagResRefutation (tseitinCNF G σ)) :
    2 ^ q ≤ π.size :=
  bsw_dag_exp_lower_bound hE hk hkm hrk
    (tseitinCNF_width_le G σ Δ hdeg)
    (tseitinCNF_vars_lt G σ)
    (fun ρ => Nat.lt_of_lt_of_le hgap (tseitin_dag_width_lower_bound G σ hV hconn e hexp ρ))
    π

/-- **End-to-End Tree-Like Resolution Exponential Lower Bound for Expanding Tseitin Formulas:**
Combines `tseitin_dag_width_lower_bound` with `bsw_tree_size_lower_bound` (Milestone 7c). -/
theorem tseitin_tree_exp_lower_bound (G : FinGraph) (σ : Nat → Bool)
    (hV : 3 ≤ G.numVerts) (hconn : IsConnected G)
    (Δ e d : Nat)
    (hdeg : ∀ v < G.numVerts, (incidentEdges G v).length ≤ Δ)
    (hexp : ∀ S : Nat → Bool,
      G.numVerts / 3 < vertCard G.numVerts S →
      vertCard G.numVerts S ≤ 2 * (G.numVerts / 3) →
      e ≤ (boundaryEdges G S).length)
    (hgap : Δ + d < e)
    (π : TreeResRefutation (tseitinCNF G σ)) :
    2 ^ d ≤ π.leaves :=
  bsw_tree_size_lower_bound
    (tseitinCNF_width_le G σ Δ hdeg)
    (fun ρ => Nat.lt_of_lt_of_le hgap (tseitin_dag_width_lower_bound G σ hV hconn e hexp ρ))
    π

/-! ## Section 5: Concrete Zero-Hypothesis Unconditional Instantiation (`completeGraph n`) -/

/-- Edge list of the complete graph `K_n`: all ordered pairs `(u, w)` with `u < w < n`. -/
def completeEdges (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun u =>
    ((List.range n).filter (fun w => decide (u < w))).map (fun w => (u, w)))

theorem mem_completeEdges_iff (n : Nat) (p : Nat × Nat) :
    p ∈ completeEdges n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  unfold completeEdges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hmap⟩
    rcases List.mem_map.mp hmap with ⟨w, hw, rfl⟩
    have hf := List.mem_filter.mp hw
    exact ⟨List.mem_range.mp hu, List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩
  · rintro ⟨hu, hw, hlt⟩
    refine ⟨p.1, List.mem_range.mpr hu, ?_⟩
    exact List.mem_map.mpr ⟨p.2,
      List.mem_filter.mpr ⟨List.mem_range.mpr hw, decide_eq_true hlt⟩, rfl⟩

/-- The complete graph `K_n` as a `FinGraph`. -/
def completeGraph (n : Nat) : FinGraph where
  numVerts := n
  edges := completeEdges n
  valid := by
    intro e he
    obtain ⟨h1, h2, hlt⟩ := (mem_completeEdges_iff n e).mp he
    exact ⟨h1, h2, Nat.ne_of_lt hlt⟩

private theorem completeEdges_nodup (n : Nat) : (completeEdges n).Nodup := by
  unfold completeEdges
  suffices ∀ us : List Nat, us.Nodup →
      (us.flatMap (fun u =>
        ((List.range n).filter (fun w => decide (u < w))).map (fun w => (u, w)))).Nodup from
    this (List.range n) List.nodup_range
  intro us hnd_u
  induction us with
  | nil => exact List.nodup_nil
  | cons u us ih =>
    rw [List.nodup_cons] at hnd_u
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hnd_u.2, ?_⟩
    · have hnd_w : ((List.range n).filter (fun w => decide (u < w))).Nodup :=
        nodup_filter' _ List.nodup_range
      exact nodup_map_inj (fun _ _ h => congrArg Prod.snd h) hnd_w
    · intro p hp1 p' hp2 heq
      subst heq
      rcases List.mem_map.mp hp1 with ⟨w, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨u', hu', hmap'⟩
      rcases List.mem_map.mp hmap' with ⟨w', _, hpair⟩
      have hu_eq : u' = u := congrArg Prod.fst hpair
      exact hnd_u.1 (hu_eq ▸ hu')

private theorem range_filter_gt_length (n u : Nat) :
    ((List.range n).filter (fun w => decide (u < w))).length = n - (u + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : u < m
    · simp [h]; omega
    · simp [h]; omega

theorem completeEdges_length (n : Nat) :
    2 * (completeEdges n).length = n * (n - 1) := by
  unfold completeEdges
  have hsum : ∀ k ≤ n,
      2 * ((List.range k).flatMap (fun u =>
        ((List.range n).filter (fun w => decide (u < w))).map (fun w => (u, w)))).length =
      k * (2 * n - k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_map, range_filter_gt_length]
      have hih := ih (by omega)
      have hmul : (j + 1) * (2 * n - (j + 1) - 1) =
          j * (2 * n - j - 1) + 2 * (n - (j + 1)) := by
        have h1 : 2 * n - j - 1 = (2 * n - (j + 1) - 1) + 1 := by omega
        rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        omega
      omega
  have h := hsum n (Nat.le_refl n)
  have hsub : 2 * n - n - 1 = n - 1 := by omega
  rwa [hsub] at h

theorem completeGraph_deg_le (n : Nat) (v : Nat) (_hv : v < n) :
    (incidentEdges (completeGraph n) v).length ≤ n := by
  have hsub : ∀ i ∈ incidentEdges (completeGraph n) v,
      ∃ w ∈ List.range n,
        match (completeGraph n).edges[i]? with
        | some (u₁, u₂) => (u₁ = v ∧ u₂ = w) ∨ (u₂ = v ∧ u₁ = w)
        | none => False := by
    intro i hi
    obtain ⟨_, u₁, u₂, he, hor⟩ := (mem_incidentEdges_iff (completeGraph n) v i).mp hi
    have hmem : (u₁, u₂) ∈ completeEdges n := by
      have hlt : i < (completeGraph n).edges.length := ((mem_incidentEdges_iff _ _ _).mp hi).1
      have := List.getElem?_eq_getElem hlt
      rw [this] at he
      injection he with hpeq
      exact hpeq ▸ List.getElem_mem hlt
    obtain ⟨hu₁, hu₂, _⟩ := (mem_completeEdges_iff n (u₁, u₂)).mp hmem
    rcases hor with rfl | rfl
    · refine ⟨u₂, List.mem_range.mpr hu₂, ?_⟩; rw [he]; exact Or.inl ⟨rfl, rfl⟩
    · refine ⟨u₁, List.mem_range.mpr hu₁, ?_⟩; rw [he]; exact Or.inr ⟨rfl, rfl⟩
  let otherVert : Nat → Nat := fun i =>
    match (completeGraph n).edges[i]? with
    | some (u₁, u₂) => if u₁ = v then u₂ else u₁
    | none => 0
  have hinj : ∀ i₁ ∈ incidentEdges (completeGraph n) v,
      ∀ i₂ ∈ incidentEdges (completeGraph n) v,
      otherVert i₁ = otherVert i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨hlt₁, u₁, w₁, he₁, hor₁⟩ := (mem_incidentEdges_iff (completeGraph n) v i₁).mp hi₁
    obtain ⟨hlt₂, u₂, w₂, he₂, hor₂⟩ := (mem_incidentEdges_iff (completeGraph n) v i₂).mp hi₂
    have hmem₁ : (u₁, w₁) ∈ completeEdges n := by
      have := List.getElem?_eq_getElem hlt₁; rw [this] at he₁
      injection he₁ with hpeq; exact hpeq ▸ List.getElem_mem hlt₁
    have hmem₂ : (u₂, w₂) ∈ completeEdges n := by
      have := List.getElem?_eq_getElem hlt₂; rw [this] at he₂
      injection he₂ with hpeq; exact hpeq ▸ List.getElem_mem hlt₂
    obtain ⟨_, _, hltp₁⟩ := (mem_completeEdges_iff n (u₁, w₁)).mp hmem₁
    obtain ⟨_, _, hltp₂⟩ := (mem_completeEdges_iff n (u₂, w₂)).mp hmem₂
    have hne₁ : u₁ ≠ w₁ := Nat.ne_of_lt hltp₁
    have hne₂ : u₂ ≠ w₂ := Nat.ne_of_lt hltp₂
    have hpair_eq : (u₁, w₁) = (u₂, w₂) := by
      dsimp only [otherVert] at heq
      rw [he₁, he₂] at heq
      rcases hor₁ with rfl | rfl <;> rcases hor₂ with rfl | rfl
      · simp only [↓reduceIte] at heq; subst heq; rfl
      · simp only [↓reduceIte, hne₂] at heq; omega
      · simp only [hne₁, ↓reduceIte] at heq; omega
      · simp only [hne₁, hne₂, ↓reduceIte] at heq; subst heq; rfl
    have he_eq : (completeGraph n).edges[i₁]'hlt₁ = (completeGraph n).edges[i₂]'hlt₂ := by
      have h1 := List.getElem?_eq_getElem hlt₁; rw [h1] at he₁; injection he₁ with hp1
      have h2 := List.getElem?_eq_getElem hlt₂; rw [h2] at he₂; injection he₂ with hp2
      rw [hp1, hp2, hpair_eq]
    exact nodup_getElem_inj (completeEdges_nodup n) hlt₁ hlt₂ he_eq
  have hnd_map : ((incidentEdges (completeGraph n) v).map otherVert).Nodup := by
    have hnd := incidentEdges_nodup (completeGraph n) v
    generalize incidentEdges (completeGraph n) v = xs at hnd hinj
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun i₁ h1 i₂ h2 =>
        hinj i₁ (List.mem_cons_of_mem _ h1) i₂ (List.mem_cons_of_mem _ h2))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      have := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba
      exact hnd.1 (this ▸ hb)
  have hsub_range : ∀ x ∈ (incidentEdges (completeGraph n) v).map otherVert, x ∈ List.range n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    obtain ⟨w, hw, hmatch⟩ := hsub i hi
    dsimp only [otherVert]
    cases he : (completeGraph n).edges[i]? with
    | none => simp [he] at hmatch
    | some p =>
      rcases p with ⟨u₁, u₂⟩
      rw [he] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [↓reduceIte]; exact hw
      · have hlt : i < (completeGraph n).edges.length := ((mem_incidentEdges_iff _ _ _).mp hi).1
        have h1 := List.getElem?_eq_getElem hlt; rw [h1] at he; injection he with hp
        have hmem : (u₁, u₂) ∈ completeEdges n := hp ▸ List.getElem_mem hlt
        have hne : u₁ ≠ u₂ := Nat.ne_of_lt ((mem_completeEdges_iff n (u₁, u₂)).mp hmem).2.2
        simp only [hne, ↓reduceIte]; exact hw
  have hle := nodup_length_le_any _ (List.range n) hnd_map hsub_range
  rw [List.length_map, List.length_range] at hle
  exact hle

/-- Quadratic edge expansion of `completeGraph n`: `|∂(S)| ≥ |S| * (n - |S|)`. -/
theorem completeGraph_boundary_ge (n : Nat) (S : Nat → Bool) :
    vertCard n S * (n - vertCard n S) ≤ (boundaryEdges (completeGraph n) S).length := by
  let inS := (List.range n).filter S
  let outS := (List.range n).filter (fun v => !(S v))
  have hin_len : inS.length = vertCard n S := rfl
  have hout_len : outS.length = n - vertCard n S := by
    have hsum : inS.length + outS.length = (List.range n).length := by
      dsimp only [inS, outS]
      generalize List.range n = xs
      induction xs with
      | nil => rfl
      | cons x xs ih => cases h : S x <;> simp [h] <;> omega
    rw [List.length_range] at hsum
    omega
  let pairs := inS.flatMap (fun u => outS.map (fun w => (u, w)))
  have hpairs_len : pairs.length = vertCard n S * (n - vertCard n S) := by
    rw [← hout_len, ← hin_len]
    dsimp only [pairs]
    induction inS with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.succ_mul, Nat.add_comm]
  have hpairs_nodup : pairs.Nodup := by
    have hnd_in : inS.Nodup := nodup_filter' _ List.nodup_range
    have hnd_out : outS.Nodup := nodup_filter' _ List.nodup_range
    dsimp only [pairs]
    generalize inS = xs at hnd_in
    induction xs with
    | nil => exact List.nodup_nil
    | cons u us ih =>
      rw [List.nodup_cons] at hnd_in
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ h => congrArg Prod.snd h) hnd_out, ih hnd_in.2, ?_⟩
      intro p hp1 p' hp2 heq
      subst heq
      rcases List.mem_map.mp hp1 with ⟨w, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨u', hu', hmap'⟩
      rcases List.mem_map.mp hmap' with ⟨w', _, hpair⟩
      have hu_eq : u' = u := congrArg Prod.fst hpair
      exact hnd_in.1 (hu_eq ▸ hu')
  -- Map each boundary edge index `i` to the ordered pair `(u_in, w_out)` with `S u_in = true, S w_out = false`.
  let toPair : Nat → Nat × Nat := fun i =>
    match (completeGraph n).edges[i]? with
    | some (u, w) => if S u then (u, w) else (w, u)
    | none => (0, 0)
  have hsub : ∀ p ∈ pairs, p ∈ (boundaryEdges (completeGraph n) S).map toPair := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨u, hu, hmap⟩
    rcases List.mem_map.mp hmap with ⟨w, hw, rfl⟩
    have hfu := List.mem_filter.mp hu
    have hfw := List.mem_filter.mp hw
    have hu_lt : u < n := List.mem_range.mp hfu.1
    have hw_lt : w < n := List.mem_range.mp hfw.1
    have hSu : S u = true := hfu.2
    have hSw : S w = false := by cases h : S w <;> simp_all
    have hne : u ≠ w := fun h => by subst h; rw [hSu] at hSw; cases hSw
    have hex_edge : ∃ i < (completeGraph n).edges.length,
        ((completeGraph n).edges[i]? = some (u, w) ∨ (completeGraph n).edges[i]? = some (w, u)) := by
      by_cases hlt : u < w
      · have hmem : (u, w) ∈ (completeGraph n).edges :=
          (mem_completeEdges_iff n (u, w)).mpr ⟨hu_lt, hw_lt, hlt⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨i, hi, Or.inl (by rw [List.getElem?_eq_getElem hi, heq])⟩
      · have hlt' : w < u := by omega
        have hmem : (w, u) ∈ (completeGraph n).edges :=
          (mem_completeEdges_iff n (w, u)).mpr ⟨hw_lt, hu_lt, hlt'⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨i, hi, Or.inr (by rw [List.getElem?_eq_getElem hi, heq])⟩
    obtain ⟨i, hi, hor⟩ := hex_edge
    refine List.mem_map.mpr ⟨i, ?_, ?_⟩
    · unfold boundaryEdges
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
      rcases hor with he | he <;> simp [he, hSu, hSw]
    · dsimp only [toPair]
      rcases hor with he | he <;> simp [he, hSu, hSw]
  have hle := nodup_length_le_any pairs ((boundaryEdges (completeGraph n) S).map toPair)
    hpairs_nodup hsub
  rw [hpairs_len, List.length_map] at hle
  exact hle

theorem completeGraph_connected (n : Nat) : IsConnected (completeGraph n) := by
  intro S hpos hlt
  change 0 < vertCard n S at hpos
  change vertCard n S < n at hlt
  have h := completeGraph_boundary_ge n S
  have hmul : 0 < vertCard n S * (n - vertCard n S) := Nat.mul_pos hpos (by omega)
  omega

/-- **Unconditional Exponential Lower Bound for General (DAG) Resolution (`completeGraph n`):**
For every `n ≥ 21`, every General (DAG) Resolution refutation `π` of the odd-charge Tseitin
formula on `K_n` has size at least `2 ^ ((n / 3) ^ 2 / 52)`. -/
theorem completeGraph_tseitin_dag_exp_lower_bound {n : Nat} (hn : 21 ≤ n)
    (π : DagResRefutation (tseitinCNF (completeGraph n) singleOddCharge)) :
    2 ^ ((n / 3) ^ 2 / 52) ≤ π.size := by
  let t := n / 3
  have ht : 7 ≤ t := by omega
  have hE2 : 2 * (completeGraph n).edges.length = n * (n - 1) := completeEdges_length n
  have hE1 : 1 ≤ (completeGraph n).edges.length := by
    have : 420 ≤ n * (n - 1) := Nat.mul_le_mul (show 21 ≤ n from hn) (show 20 ≤ n - 1 by omega)
    omega
  let k := (t * t) / 2
  let r := 25
  let q := (t * t) / 52
  have hk1 : 1 ≤ k := by
    have : 49 ≤ t * t := Nat.mul_le_mul ht ht
    omega
  have hkn : n ≤ k := by
    have h1 : 3 * t + 2 ≥ n := by omega
    have h2 : 7 * t ≤ t * t := Nat.mul_le_mul_right t ht
    omega
  have hkm : k < 2 * (completeGraph n).edges.length := by
    have h1 : 3 * t ≤ n := by omega
    have h2 : (3 * t) * (3 * t - 1) ≤ n * (n - 1) :=
      Nat.mul_le_mul h1 (by omega)
    have h3 : t * t ≤ (3 * t) * (3 * t - 1) := by
      have : t ≤ 3 * t := by omega
      have : t ≤ 3 * t - 1 := by omega
      exact Nat.mul_le_mul ‹t ≤ 3 * t› ‹t ≤ 3 * t - 1›
    omega
  have hrk : 2 * (completeGraph n).edges.length ≤ r * k := by
    have h1 : n ≤ 3 * t + 2 := by omega
    have h2 : n * (n - 1) ≤ (3 * t + 2) * (3 * t + 1) :=
      Nat.mul_le_mul h1 (by omega)
    have h3 : (3 * t + 2) * (3 * t + 1) = 9 * (t * t) + 9 * t + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : 3 * t * (3 * t) = 9 * (t * t) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm t 3 t, ← Nat.mul_assoc]
      omega
    have h4 : 9 * t + 2 ≤ 2 * (t * t) := by
      have : 7 * t ≤ t * t := Nat.mul_le_mul_right t ht
      omega
    have h5 : 11 * (t * t) ≤ 25 * ((t * t) / 2) := by
      have : 49 ≤ t * t := Nat.mul_le_mul ht ht
      omega
    omega
  have hgap : max n k + q * r < t * t := by
    have hmax : max n k = k := Nat.max_eq_right hkn
    rw [hmax]
    have : 49 ≤ t * t := Nat.mul_le_mul ht ht
    omega
  have hexp : ∀ S : Nat → Bool,
      t < vertCard n S → vertCard n S ≤ 2 * t → t * t ≤ (boundaryEdges (completeGraph n) S).length := by
    intro S hgt hle
    have hbd := completeGraph_boundary_ge n S
    have hmul : t * t ≤ vertCard n S * (n - vertCard n S) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans hmul hbd
  have hpow_eq : (n / 3) ^ 2 = t * t := by simp [Nat.pow_two, t]
  rw [hpow_eq]
  exact tseitin_dag_exp_lower_bound (completeGraph n) singleOddCharge
    (show 3 ≤ (completeGraph n).numVerts by dsimp [completeGraph]; omega)
    hE1 (completeGraph_connected n)
    n (t * t) k r q
    (completeGraph_deg_le n) hexp hk1 hkm hrk hgap π

/-- Concrete triangle graph `K_3` (`3` vertices, `3` edges) for finite `#guard` checks. -/
def triangleTseitin : CNF := tseitinCNF (completeGraph 3) singleOddCharge

theorem triangleTseitin_unsat : ¬ Satisfiable triangleTseitin :=
  tseitinCNF_unsat (completeGraph 3) singleOddCharge
    (totalCharge_singleOddCharge (show 1 ≤ (completeGraph 3).numVerts by decide))

end Theory.Frontier.DAGResolutionLowerBound
