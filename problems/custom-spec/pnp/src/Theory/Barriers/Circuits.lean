import Core.Defs
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP
import Theory.Ground.Reductions
import Theory.Ground.CookLevinTableau

/-!
# Barriers & Circuit Complexity — Boolean Circuits and `P ⊆ P/poly`

Formalizes:
1. Straight-line Boolean circuits (`Gate`, `Circuit`, `evalGates`, `evalCircuit`).
2. Non-uniform polynomial-size circuit class `InPPoly` (**P/poly**).
3. Explicit polynomial-size circuit compiler `dtmCircuit M S n` simulating an `S`-step
   execution of a deterministic Turing machine `M` on inputs of length `n`, reusing
   `CookLevinTableau`'s shifted tape-index semantics (`zipperCell`, `runWithPos`).
4. Kernel-verified proof of **`p_subset_ppoly : InP L → InPPoly L`**.
-/

namespace Theory.Barriers.Circuits

open Core.Defs
open Theory.Ground.Basic
open Theory.Ground.PSubsetNP
open Theory.Ground.Reductions
open Theory.Ground.CookLevinTableau

/-! ## Straight-Line Boolean Circuits & `P/poly` -/

/-- A gate in a straight-line Boolean circuit over `n` input wires `0 .. n - 1`.
Gate `k` (0-indexed) writes its output to wire `n + k`. -/
inductive Gate where
  | const (b : Bool)
  | wire (w : Nat)
  | not (w : Nat)
  | and (w₁ w₂ : Nat)
  | or (w₁ w₂ : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a single gate against the current wire environment `env`. -/
def evalGate (env : List Bool) : Gate → Bool
  | .const b => b
  | .wire w => env.getD w false
  | .not w => !(env.getD w false)
  | .and w₁ w₂ => env.getD w₁ false && env.getD w₂ false
  | .or w₁ w₂ => env.getD w₁ false || env.getD w₂ false

/-- Evaluate a list of gates sequentially, appending each gate's output wire. -/
def evalGates (env : List Bool) : List Gate → List Bool
  | [] => env
  | g :: gs => evalGates (env ++ [evalGate env g]) gs

/-- A Boolean circuit on `n` input bits: a list of gates and a designated output wire. -/
structure Circuit (n : Nat) where
  gates : List Gate
  output : Nat
  deriving DecidableEq, Repr

/-- Size of a circuit, measured as its number of gates. -/
def circuitSize {n : Nat} (C : Circuit n) : Nat :=
  C.gates.length

/-- Evaluate `C : Circuit n` on bitstring `x` (taking the first `n` bits, padded with `false`). -/
def evalCircuit {n : Nat} (C : Circuit n) (x : Bitstring) : Bool :=
  let initEnv := (List.range n).map fun i => x.getD i false
  (evalGates initEnv C.gates).getD C.output false

/-- Non-uniform complexity class **P/poly**: languages decided by a family of
polynomial-size Boolean circuits. -/
def InPPoly (L : DecisionLanguage) : Prop :=
  ∃ (C : ∀ n : Nat, Circuit n) (p : Nat → Nat),
    PolyBound p ∧
    (∀ n : Nat, circuitSize (C n) ≤ p n) ∧
    (∀ x : Bitstring, L x ↔ evalCircuit (C x.length) x = true)

/-! ## Basic `evalGates` & List Lemmas -/

theorem evalGates_length (env : List Bool) :
    ∀ gs : List Gate, (evalGates env gs).length = env.length + gs.length
  | [] => by simp [evalGates]
  | g :: gs => by
    simp only [evalGates, List.length_cons]
    rw [evalGates_length _ gs, List.length_append]
    simp only [List.length_singleton]
    omega

theorem evalGates_append (env : List Bool) (gs₁ gs₂ : List Gate) :
    evalGates env (gs₁ ++ gs₂) = evalGates (evalGates env gs₁) gs₂ := by
  induction gs₁ generalizing env with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.cons_append, evalGates]
    exact ih (env ++ [evalGate env g])

theorem list_getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

theorem list_getD_append_singleton {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  simp [List.getD]

theorem evalGates_getD_lt (env : List Bool) (gs : List Gate) (i : Nat) (hi : i < env.length) :
    (evalGates env gs).getD i false = env.getD i false := by
  induction gs generalizing env with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates]
    have hi' : i < (env ++ [evalGate env g]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hi', list_getD_append_left env [evalGate env g] i false hi]

theorem evalGates_singleton (env : List Bool) (g : Gate) :
    (evalGates env [g]).getD env.length false = evalGate env g := by
  simp only [evalGates, list_getD_append_singleton]

private theorem range_getD (m i : Nat) (hi : i < m) :
    (List.range m).getD i 0 = i := by
  simp [List.getD, hi]

private theorem list_length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun u hu => h u (by simp [hu]))
    have hmul : (as.length + 1) * k = as.length * k + k := Nat.succ_mul as.length k
    omega

private theorem list_length_filterMap_le {α β : Type} (xs : List α) (f : α → Option β) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a with
    | none => simp only; omega
    | some _ => simp only [List.length_cons]; omega

/-! ## Stateful Circuit Builder Combinators -/

/-- Monotonic circuit builder accumulating gates over `numInputs` input wires. -/
structure CBuilder where
  numInputs : Nat
  gates : List Gate

/-- Index of the next wire to be allocated by `b`. -/
def CBuilder.nextWire (b : CBuilder) : Nat :=
  b.numInputs + b.gates.length

/-- Wire environment produced by evaluating `b` on an input `x` of length `b.numInputs`. -/
def CBuilder.eval (b : CBuilder) (x : Bitstring) : List Bool :=
  evalGates ((List.range b.numInputs).map fun i => x.getD i false) b.gates

theorem CBuilder.eval_length (b : CBuilder) (x : Bitstring) :
    (b.eval x).length = b.nextWire := by
  unfold CBuilder.eval CBuilder.nextWire
  rw [evalGates_length, List.length_map, List.length_range]

/-- Prefix extension relation between two builders: `b₂` appends gates onto `b₁`. -/
def Extends (b₁ b₂ : CBuilder) : Prop :=
  b₂.numInputs = b₁.numInputs ∧ ∃ extra : List Gate, b₂.gates = b₁.gates ++ extra

theorem extends_refl (b : CBuilder) : Extends b b :=
  ⟨rfl, [], by simp⟩

theorem extends_trans {b₁ b₂ b₃ : CBuilder} (h₁₂ : Extends b₁ b₂) (h₂₃ : Extends b₂ b₃) :
    Extends b₁ b₃ := by
  rcases h₁₂ with ⟨hn₁, e₁, hg₁⟩
  rcases h₂₃ with ⟨hn₂, e₂, hg₂⟩
  exact ⟨hn₂.trans hn₁, e₁ ++ e₂, by rw [hg₂, hg₁, List.append_assoc]⟩

theorem extends_nextWire_le {b₁ b₂ : CBuilder} (h : Extends b₁ b₂) :
    b₁.nextWire ≤ b₂.nextWire := by
  rcases h with ⟨hn, e, hg⟩
  unfold CBuilder.nextWire
  rw [hn, hg, List.length_append]
  omega

theorem extends_eval_eq {b₁ b₂ : CBuilder} (h : Extends b₁ b₂) (x : Bitstring)
    (w : Nat) (hw : w < b₁.nextWire) :
    (b₂.eval x).getD w false = (b₁.eval x).getD w false := by
  rcases h with ⟨hn, e, hg⟩
  unfold CBuilder.eval
  rw [hn, hg, evalGates_append]
  apply evalGates_getD_lt
  rw [evalGates_length, List.length_map, List.length_range]
  exact hw

/-- Emit a single gate and return `(updatedBuilder, outputWire)`. -/
def emit (b : CBuilder) (g : Gate) : CBuilder × Nat :=
  ({ b with gates := b.gates ++ [g] }, b.nextWire)

theorem emit_extends (b : CBuilder) (g : Gate) : Extends b (emit b g).1 :=
  ⟨rfl, [g], rfl⟩

theorem emit_size (b : CBuilder) (g : Gate) :
    (emit b g).1.gates.length = b.gates.length + 1 := by
  simp [emit]

theorem emit_wire_lt (b : CBuilder) (g : Gate) :
    (emit b g).2 < (emit b g).1.nextWire := by
  simp [emit, CBuilder.nextWire]

theorem emit_eval (b : CBuilder) (g : Gate) (x : Bitstring) :
    ((emit b g).1.eval x).getD (emit b g).2 false = evalGate (b.eval x) g := by
  unfold emit CBuilder.eval CBuilder.nextWire
  dsimp only
  rw [evalGates_append]
  have hlen : (evalGates ((List.range b.numInputs).map fun i => x.getD i false) b.gates).length =
      b.numInputs + b.gates.length := by
    rw [evalGates_length, List.length_map, List.length_range]
  rw [← hlen]
  exact evalGates_singleton _ g

/-- Emit a 3-input AND (`w₁ && w₂ && w₃`) using 2 `and` gates. -/
def emitAnd3 (b : CBuilder) (w₁ w₂ w₃ : Nat) : CBuilder × Nat :=
  let (b₁, u) := emit b (.and w₁ w₂)
  emit b₁ (.and u w₃)

theorem emitAnd3_extends (b : CBuilder) (w₁ w₂ w₃ : Nat) :
    Extends b (emitAnd3 b w₁ w₂ w₃).1 :=
  extends_trans (emit_extends b _) (emit_extends _ _)

theorem emitAnd3_size (b : CBuilder) (w₁ w₂ w₃ : Nat) :
    (emitAnd3 b w₁ w₂ w₃).1.gates.length = b.gates.length + 2 := by
  simp [emitAnd3, emit_size]

theorem emitAnd3_wire_lt (b : CBuilder) (w₁ w₂ w₃ : Nat) :
    (emitAnd3 b w₁ w₂ w₃).2 < (emitAnd3 b w₁ w₂ w₃).1.nextWire :=
  emit_wire_lt _ _

theorem emitAnd3_eval (b : CBuilder) (w₁ w₂ w₃ : Nat) (x : Bitstring)
    (h₃ : w₃ < b.nextWire) :
    ((emitAnd3 b w₁ w₂ w₃).1.eval x).getD (emitAnd3 b w₁ w₂ w₃).2 false =
      ((b.eval x).getD w₁ false && (b.eval x).getD w₂ false && (b.eval x).getD w₃ false) := by
  unfold emitAnd3
  dsimp only
  rw [emit_eval]
  simp only [evalGate]
  rw [emit_eval, extends_eval_eq (emit_extends b _) x w₃ h₃]
  rfl

/-- Emit a linear OR-chain over wire list `ws` starting from accumulator wire `acc`. -/
def emitOrFold (b : CBuilder) (acc : Nat) : List Nat → CBuilder × Nat
  | [] => (b, acc)
  | w :: ws =>
    let (b₁, acc') := emit b (.or acc w)
    emitOrFold b₁ acc' ws

theorem emitOrFold_extends (b : CBuilder) (acc : Nat) (ws : List Nat) :
    Extends b (emitOrFold b acc ws).1 := by
  induction ws generalizing b acc with
  | nil => exact extends_refl b
  | cons w ws ih =>
    simp only [emitOrFold]
    exact extends_trans (emit_extends b _) (ih _ _)

theorem emitOrFold_size (b : CBuilder) (acc : Nat) (ws : List Nat) :
    (emitOrFold b acc ws).1.gates.length = b.gates.length + ws.length := by
  induction ws generalizing b acc with
  | nil => simp [emitOrFold]
  | cons w ws ih =>
    simp only [emitOrFold, List.length_cons]
    rw [ih, emit_size]
    omega

theorem emitOrFold_wire_lt (b : CBuilder) (acc : Nat) (ws : List Nat) (hacc : acc < b.nextWire) :
    (emitOrFold b acc ws).2 < (emitOrFold b acc ws).1.nextWire := by
  induction ws generalizing b acc with
  | nil => exact hacc
  | cons w ws ih =>
    simp only [emitOrFold]
    exact ih _ _ (emit_wire_lt b _)

theorem emitOrFold_eval (b : CBuilder) (acc : Nat) (ws : List Nat) (x : Bitstring)
    (hacc : acc < b.nextWire) (hws : ∀ w ∈ ws, w < b.nextWire) :
    ((emitOrFold b acc ws).1.eval x).getD (emitOrFold b acc ws).2 false =
      ((b.eval x).getD acc false || ws.any (fun w => (b.eval x).getD w false)) := by
  induction ws generalizing b acc with
  | nil => simp [emitOrFold]
  | cons w ws ih =>
    simp only [emitOrFold, List.any_cons]
    have hws' : ∀ u ∈ ws, u < (emit b (.or acc w)).1.nextWire := fun u hu =>
      Nat.lt_of_lt_of_le (hws u (by simp [hu])) (extends_nextWire_le (emit_extends b _))
    rw [ih _ _ (emit_wire_lt b _) hws']
    rw [emit_eval]
    simp only [evalGate]
    have hany : ∀ ls : List Nat, (∀ u ∈ ls, u < b.nextWire) →
        ls.any (fun u => ((emit b (.or acc w)).1.eval x).getD u false) =
        ls.any (fun u => (b.eval x).getD u false) := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons u us ihu =>
        intro hls
        simp only [List.any_cons]
        rw [extends_eval_eq (emit_extends b _) x u (hls u (by simp)),
            ihu (fun v hv => hls v (by simp [hv]))]
    rw [hany ws (fun u hu => hws u (by simp [hu])), Bool.or_assoc]

/-- Emit the disjunction of a list of wires `ws` (returning `false` on `[]`). -/
def emitOrList (b : CBuilder) (ws : List Nat) : CBuilder × Nat :=
  let (b₀, z) := emit b (.const false)
  emitOrFold b₀ z ws

theorem emitOrList_extends (b : CBuilder) (ws : List Nat) :
    Extends b (emitOrList b ws).1 :=
  extends_trans (emit_extends b _) (emitOrFold_extends _ _ ws)

theorem emitOrList_size (b : CBuilder) (ws : List Nat) :
    (emitOrList b ws).1.gates.length = b.gates.length + 1 + ws.length := by
  simp [emitOrList, emitOrFold_size, emit_size]

theorem emitOrList_wire_lt (b : CBuilder) (ws : List Nat) :
    (emitOrList b ws).2 < (emitOrList b ws).1.nextWire :=
  emitOrFold_wire_lt _ _ ws (emit_wire_lt b _)

theorem emitOrList_eval (b : CBuilder) (ws : List Nat) (x : Bitstring)
    (hws : ∀ w ∈ ws, w < b.nextWire) :
    ((emitOrList b ws).1.eval x).getD (emitOrList b ws).2 false =
      ws.any (fun w => (b.eval x).getD w false) := by
  unfold emitOrList
  dsimp only
  have hws' : ∀ w ∈ ws, w < (emit b (.const false)).1.nextWire := fun w hw =>
    Nat.lt_of_lt_of_le (hws w hw) (extends_nextWire_le (emit_extends b _))
  rw [emitOrFold_eval _ _ ws x (emit_wire_lt b _) hws']
  rw [emit_eval]
  simp only [evalGate, Bool.false_or]
  induction ws with
  | nil => rfl
  | cons u us ih =>
    simp only [List.any_cons]
    rw [extends_eval_eq (emit_extends b _) x u (hws u (by simp)),
        ih (fun v hv => hws v (by simp [hv])) (fun v hv => hws' v (by simp [hv]))]

/-! ## Generic List-Mapping Builder & DNF-3 Combinator -/

/-- Fold a wire-producing builder step over a list `xs`, collecting the allocated wires
in the same order as `xs`. -/
def emitList {α : Type} (step : CBuilder → α → CBuilder × Nat) :
    CBuilder → List α → CBuilder × List Nat
  | b, [] => (b, [])
  | b, a :: as =>
    let (b₁, w) := step b a
    let (b₂, ws) := emitList step b₁ as
    (b₂, w :: ws)

theorem emitList_extends {α : Type} (step : CBuilder → α → CBuilder × Nat)
    (hstep : ∀ b a, Extends b (step b a).1) (b : CBuilder) (xs : List α) :
    Extends b (emitList step b xs).1 := by
  induction xs generalizing b with
  | nil => exact extends_refl b
  | cons a as ih =>
    simp only [emitList]
    exact extends_trans (hstep b a) (ih _)

theorem emitList_length {α : Type} (step : CBuilder → α → CBuilder × Nat)
    (b : CBuilder) (xs : List α) :
    (emitList step b xs).2.length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons a as ih => simp [emitList, ih]

theorem emitList_size_le {α : Type} (step : CBuilder → α → CBuilder × Nat) (k : Nat)
    (hsz : ∀ b a, (step b a).1.gates.length ≤ b.gates.length + k)
    (b : CBuilder) (xs : List α) :
    (emitList step b xs).1.gates.length ≤ b.gates.length + xs.length * k := by
  induction xs generalizing b with
  | nil => simp [emitList]
  | cons a as ih =>
    simp only [emitList, List.length_cons]
    have h1 := ih (step b a).1
    have h2 := hsz b a
    have hmul : (as.length + 1) * k = as.length * k + k := Nat.succ_mul as.length k
    omega

theorem emitList_wires_lt {α : Type} (step : CBuilder → α → CBuilder × Nat)
    (hstep : ∀ b a, Extends b (step b a).1)
    (hlt : ∀ b a, (step b a).2 < (step b a).1.nextWire)
    (b : CBuilder) (xs : List α) :
    ∀ w ∈ (emitList step b xs).2, w < (emitList step b xs).1.nextWire := by
  induction xs generalizing b with
  | nil => simp [emitList]
  | cons a as ih =>
    simp only [emitList, List.mem_cons]
    rintro w (rfl | hmem)
    · exact Nat.lt_of_lt_of_le (hlt b a)
        (extends_nextWire_le (emitList_extends step hstep _ as))
    · exact ih _ w hmem

theorem emitList_getD_eval {α : Type} (step : CBuilder → α → CBuilder × Nat)
    (hstep : ∀ b a, Extends b (step b a).1)
    (hlt : ∀ b a, (step b a).2 < (step b a).1.nextWire)
    (P : α → Bool) (x : Bitstring) (b₀ : CBuilder) (xs₀ : List α)
    (heval : ∀ b a, a ∈ xs₀ → Extends b₀ b →
      ((step b a).1.eval x).getD (step b a).2 false = P a)
    (b : CBuilder) (hb : Extends b₀ b) (xs : List α) (hsub : ∀ a ∈ xs, a ∈ xs₀)
    (i : Nat) (hi : i < xs.length) (d : α) :
    ((emitList step b xs).1.eval x).getD ((emitList step b xs).2.getD i 0) false =
      P (xs.getD i d) := by
  induction xs generalizing b i with
  | nil => simp at hi
  | cons a as ih =>
    simp only [emitList]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      have hext := emitList_extends step hstep (step b a).1 as
      rw [extends_eval_eq hext x (step b a).2 (hlt b a)]
      exact heval b a (hsub a (by simp)) hb
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact ih (step b a).1 (extends_trans hb (hstep b a))
        (fun u hu => hsub u (by simp [hu])) i' (by simp at hi; omega)

theorem emitList_any_eval {α : Type} (step : CBuilder → α → CBuilder × Nat)
    (hstep : ∀ b a, Extends b (step b a).1)
    (hlt : ∀ b a, (step b a).2 < (step b a).1.nextWire)
    (P : α → Bool) (x : Bitstring) (b₀ : CBuilder) (xs₀ : List α)
    (heval : ∀ b a, a ∈ xs₀ → Extends b₀ b →
      ((step b a).1.eval x).getD (step b a).2 false = P a)
    (b : CBuilder) (hb : Extends b₀ b) (xs : List α) (hsub : ∀ a ∈ xs, a ∈ xs₀) :
    (emitList step b xs).2.any (fun w => ((emitList step b xs).1.eval x).getD w false) =
      xs.any P := by
  induction xs generalizing b with
  | nil => rfl
  | cons a as ih =>
    simp only [emitList, List.any_cons]
    have hext := emitList_extends step hstep (step b a).1 as
    rw [extends_eval_eq hext x (step b a).2 (hlt b a)]
    rw [heval b a (hsub a (by simp)) hb]
    rw [ih (step b a).1 (extends_trans hb (hstep b a)) (fun u hu => hsub u (by simp [hu]))]

/-- Emit a disjunction of 3-way ANDs: `⋁_{(w₁, w₂, w₃) ∈ triples} (w₁ && w₂ && w₃)`. -/
def emitOrAnd3 (b : CBuilder) (triples : List (Nat × Nat × Nat)) : CBuilder × Nat :=
  let (b₁, ws) := emitList (fun b t => emitAnd3 b t.1 t.2.1 t.2.2) b triples
  emitOrList b₁ ws

theorem emitOrAnd3_extends (b : CBuilder) (triples : List (Nat × Nat × Nat)) :
    Extends b (emitOrAnd3 b triples).1 :=
  extends_trans
    (emitList_extends _ (fun b t => emitAnd3_extends b t.1 t.2.1 t.2.2) b triples)
    (emitOrList_extends _ _)

theorem emitOrAnd3_size_le (b : CBuilder) (triples : List (Nat × Nat × Nat)) :
    (emitOrAnd3 b triples).1.gates.length ≤ b.gates.length + 3 * triples.length + 1 := by
  unfold emitOrAnd3
  dsimp only
  rw [emitOrList_size, emitList_length]
  have h1 := emitList_size_le (fun b (t : Nat × Nat × Nat) => emitAnd3 b t.1 t.2.1 t.2.2) 2
    (fun b t => by rw [emitAnd3_size]; exact Nat.le_refl _) b triples
  omega

theorem emitOrAnd3_wire_lt (b : CBuilder) (triples : List (Nat × Nat × Nat)) :
    (emitOrAnd3 b triples).2 < (emitOrAnd3 b triples).1.nextWire :=
  emitOrList_wire_lt _ _

theorem emitOrAnd3_eval (b : CBuilder) (triples : List (Nat × Nat × Nat)) (x : Bitstring)
    (hvalid : ∀ t ∈ triples, t.1 < b.nextWire ∧ t.2.1 < b.nextWire ∧ t.2.2 < b.nextWire) :
    ((emitOrAnd3 b triples).1.eval x).getD (emitOrAnd3 b triples).2 false =
      triples.any (fun t =>
        (b.eval x).getD t.1 false && (b.eval x).getD t.2.1 false && (b.eval x).getD t.2.2 false) := by
  unfold emitOrAnd3
  dsimp only
  have hws : ∀ w ∈ (emitList (fun b (t : Nat × Nat × Nat) => emitAnd3 b t.1 t.2.1 t.2.2) b triples).2,
      w < (emitList (fun b (t : Nat × Nat × Nat) => emitAnd3 b t.1 t.2.1 t.2.2) b triples).1.nextWire :=
    emitList_wires_lt _ (fun b t => emitAnd3_extends b t.1 t.2.1 t.2.2)
      (fun b t => emitAnd3_wire_lt b t.1 t.2.1 t.2.2) b triples
  rw [emitOrList_eval _ _ x hws]
  exact emitList_any_eval
    (fun b (t : Nat × Nat × Nat) => emitAnd3 b t.1 t.2.1 t.2.2)
    (fun b t => emitAnd3_extends b t.1 t.2.1 t.2.2)
    (fun b t => emitAnd3_wire_lt b t.1 t.2.1 t.2.2)
    (fun t => (b.eval x).getD t.1 false && (b.eval x).getD t.2.1 false && (b.eval x).getD t.2.2 false)
    x b triples
    (fun b' t ht hb => by
      rcases hvalid t ht with ⟨h1, h2, h3⟩
      have h3' : t.2.2 < b'.nextWire := Nat.lt_of_lt_of_le h3 (extends_nextWire_le hb)
      rw [emitAnd3_eval b' t.1 t.2.1 t.2.2 x h3',
          extends_eval_eq hb x t.1 h1,
          extends_eval_eq hb x t.2.1 h2,
          extends_eval_eq hb x t.2.2 h3])
    b (extends_refl b) triples (fun _ ha => ha)

/-! ## DTM Layer Simulation Circuit (`dtmCircuit`) -/

/-- Inverse of `symIdx` on `{0, 1, 2}`. -/
def symOfIdx : Nat → TapeSymbol
  | 0 => .blank
  | 1 => .bit false
  | _ => .bit true

theorem symOfIdx_symIdx (s : TapeSymbol) : symOfIdx (symIdx s) = s := by
  cases s with
  | blank => rfl
  | bit b => cases b <;> rfl

/-- Wire table representing one complete time slice `t` of a `DTM` execution. -/
structure LayerWires where
  cellWires : List Nat   -- length `3 * W`, index `3 * j + symIdx s`
  headWires : List Nat   -- length `W`, index `j`
  stateWires : List Nat  -- length `Q`, index `q`

def LayerWires.cell (L : LayerWires) (j : Nat) (s : TapeSymbol) : Nat :=
  L.cellWires.getD (3 * j + symIdx s) 0

def LayerWires.head (L : LayerWires) (j : Nat) : Nat :=
  L.headWires.getD j 0

def LayerWires.state (L : LayerWires) (q : Nat) : Nat :=
  L.stateWires.getD q 0

/-- All wires of `L` are allocated strictly below `b.nextWire`. -/
def LayerValid (M : DTM) (S : Nat) (b : CBuilder) (L : LayerWires) : Prop :=
  (∀ j < tblWidth S, ∀ s : TapeSymbol, L.cell j s < b.nextWire) ∧
  (∀ j < tblWidth S, L.head j < b.nextWire) ∧
  (∀ q < M.numStates, L.state q < b.nextWire)

/-- Correctness invariant: layer `L` in builder `b` matches `runWithPos M (initConfig M x) S t`. -/
def LayerMatches (M : DTM) (S t : Nat) (x : Bitstring) (b : CBuilder) (L : LayerWires) : Prop :=
  let (cfg, h) := runWithPos M (initConfig M x) S t
  (∀ j < tblWidth S, ∀ s : TapeSymbol,
    (b.eval x).getD (L.cell j s) false = decide (zipperCell cfg.tape h j = s)) ∧
  (∀ j < tblWidth S,
    (b.eval x).getD (L.head j) false = decide (h = j)) ∧
  (∀ q < M.numStates,
    (b.eval x).getD (L.state q) false = decide (cfg.state.val = q))

/-! ### Initial Layer (`t = 0`) -/

/-- Gate computing initial cell `(j, symIdx = r)` at `t = 0` on an input of length `n`. -/
def initCellGate (S n idx : Nat) : Gate :=
  let j := idx / 3
  let r := idx % 3
  if S ≤ j ∧ j < S + n then
    if r = 0 then .const false
    else if r = 1 then .not (j - S)
    else .wire (j - S)
  else
    .const (decide (r = 0))

/-- Build layer `t = 0` for `M` on inputs of length `n` with step budget `S`. -/
def emitInitLayer (M : DTM) (S n : Nat) : CBuilder × LayerWires :=
  let W := tblWidth S
  let b₀ : CBuilder := { numInputs := n, gates := [] }
  let (b₁, cws) := emitList (fun b idx => emit b (initCellGate S n idx)) b₀ (List.range (3 * W))
  let (b₂, hws) := emitList (fun b j => emit b (.const (decide (j = S)))) b₁ (List.range W)
  let (b₃, sws) := emitList (fun b q => emit b (.const (decide (q = M.start.val)))) b₂ (List.range M.numStates)
  (b₃, { cellWires := cws, headWires := hws, stateWires := sws })

theorem emitInitLayer_numInputs (M : DTM) (S n : Nat) :
    (emitInitLayer M S n).1.numInputs = n := by
  unfold emitInitLayer
  dsimp only
  let b₀ : CBuilder := { numInputs := n, gates := [] }
  let r₁ := emitList (fun b idx => emit b (initCellGate S n idx)) b₀ (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b j => emit b (.const (decide (j = S)))) r₁.1 (List.range (tblWidth S))
  have h1 := emitList_extends (fun b idx => emit b (initCellGate S n idx))
    (fun b _ => emit_extends b _) b₀ (List.range (3 * tblWidth S))
  have h2 := emitList_extends (fun b j => emit b (.const (decide (j = S))))
    (fun b _ => emit_extends b _) r₁.1 (List.range (tblWidth S))
  have h3 := emitList_extends (fun b q => emit b (.const (decide (q = M.start.val))))
    (fun b _ => emit_extends b _) r₂.1 (List.range M.numStates)
  exact (extends_trans (extends_trans h1 h2) h3).1

theorem emitInitLayer_size (M : DTM) (S n : Nat) :
    (emitInitLayer M S n).1.gates.length ≤ 4 * tblWidth S + M.numStates := by
  unfold emitInitLayer
  dsimp only
  let b₀ : CBuilder := { numInputs := n, gates := [] }
  let r₁ := emitList (fun b idx => emit b (initCellGate S n idx)) b₀ (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b j => emit b (.const (decide (j = S)))) r₁.1 (List.range (tblWidth S))
  have h1 := emitList_size_le (fun b idx => emit b (initCellGate S n idx)) 1
    (fun b _ => by rw [emit_size]; exact Nat.le_refl _) b₀ (List.range (3 * tblWidth S))
  have h2 := emitList_size_le (fun b j => emit b (.const (decide (j = S)))) 1
    (fun b _ => by rw [emit_size]; exact Nat.le_refl _) r₁.1 (List.range (tblWidth S))
  have h3 := emitList_size_le (fun b q => emit b (.const (decide (q = M.start.val)))) 1
    (fun b _ => by rw [emit_size]; exact Nat.le_refl _) r₂.1 (List.range M.numStates)
  dsimp only [b₀, r₁, r₂] at h1 h2 h3
  simp only [List.length_range, List.length_nil, Nat.mul_one, Nat.zero_add] at h1 h2 h3
  omega

theorem emitInitLayer_valid (M : DTM) (S n : Nat) :
    LayerValid M S (emitInitLayer M S n).1 (emitInitLayer M S n).2 := by
  unfold emitInitLayer
  dsimp only
  let b₀ : CBuilder := { numInputs := n, gates := [] }
  let r₁ := emitList (fun b idx => emit b (initCellGate S n idx)) b₀ (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b j => emit b (.const (decide (j = S)))) r₁.1 (List.range (tblWidth S))
  let r₃ := emitList (fun b q => emit b (.const (decide (q = M.start.val)))) r₂.1 (List.range M.numStates)
  change LayerValid M S r₃.1 { cellWires := r₁.2, headWires := r₂.2, stateWires := r₃.2 }
  have he12 : Extends r₁.1 r₂.1 := emitList_extends _ (fun b _ => emit_extends b _) _ _
  have he23 : Extends r₂.1 r₃.1 := emitList_extends _ (fun b _ => emit_extends b _) _ _
  have he13 : Extends r₁.1 r₃.1 := extends_trans he12 he23
  refine ⟨?_, ?_, ?_⟩
  · intro j hj s
    have hidx : 3 * j + symIdx s < r₁.2.length := by
      rw [emitList_length, List.length_range]; have := symIdx_lt s; omega
    have hmem : r₁.2.getD (3 * j + symIdx s) 0 ∈ r₁.2 := by
      simp [List.getD, hidx]
    exact Nat.lt_of_lt_of_le
      (emitList_wires_lt _ (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _) _ _ _ hmem)
      (extends_nextWire_le he13)
  · intro j hj
    have hj' : j < r₂.2.length := by rw [emitList_length, List.length_range]; exact hj
    have hmem : r₂.2.getD j 0 ∈ r₂.2 := by simp [List.getD, hj']
    exact Nat.lt_of_lt_of_le
      (emitList_wires_lt _ (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _) _ _ _ hmem)
      (extends_nextWire_le he23)
  · intro q hq
    have hq' : q < r₃.2.length := by rw [emitList_length, List.length_range]; exact hq
    have hmem : r₃.2.getD q 0 ∈ r₃.2 := by simp [List.getD, hq']
    exact emitList_wires_lt _ (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _) _ _ _ hmem

private theorem init_env_getD (n : Nat) (x : Bitstring) (b : CBuilder)
    (hnum : b.numInputs = n) (k : Nat) (hk : k < n) :
    (b.eval x).getD k false = x.getD k false := by
  unfold CBuilder.eval
  rw [hnum]
  have hlt : k < ((List.range n).map fun i => x.getD i false).length := by
    simp [hk]
  rw [evalGates_getD_lt _ _ k hlt]
  simp [List.getD, hk]

theorem emitInitLayer_matches (M : DTM) (S : Nat) (x : Bitstring) :
    LayerMatches M S 0 x (emitInitLayer M S x.length).1 (emitInitLayer M S x.length).2 := by
  unfold emitInitLayer
  dsimp only
  let n := x.length
  let b₀ : CBuilder := { numInputs := n, gates := [] }
  let r₁ := emitList (fun b idx => emit b (initCellGate S n idx)) b₀ (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b j => emit b (.const (decide (j = S)))) r₁.1 (List.range (tblWidth S))
  let r₃ := emitList (fun b q => emit b (.const (decide (q = M.start.val)))) r₂.1 (List.range M.numStates)
  change LayerMatches M S 0 x r₃.1 { cellWires := r₁.2, headWires := r₂.2, stateWires := r₃.2 }
  have he12 : Extends r₁.1 r₂.1 := emitList_extends _ (fun b _ => emit_extends b _) _ _
  have he23 : Extends r₂.1 r₃.1 := emitList_extends _ (fun b _ => emit_extends b _) _ _
  have he13 : Extends r₁.1 r₃.1 := extends_trans he12 he23
  refine ⟨?_, ?_, ?_⟩
  · intro j hj s
    have hs : symIdx s < 3 := symIdx_lt s
    have hidx_lt : 3 * j + symIdx s < (List.range (3 * tblWidth S)).length := by
      rw [List.length_range]; omega
    have hmem : r₁.2.getD (3 * j + symIdx s) 0 ∈ r₁.2 := by
      have hlen : 3 * j + symIdx s < r₁.2.length := by rw [emitList_length]; exact hidx_lt
      simp [List.getD, hlen]
    have hw_lt : r₁.2.getD (3 * j + symIdx s) 0 < r₁.1.nextWire :=
      emitList_wires_lt _ (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _) _ _ _ hmem
    unfold LayerWires.cell
    dsimp only
    rw [extends_eval_eq he13 x _ hw_lt]
    have hev := emitList_getD_eval (fun b idx => emit b (initCellGate S n idx))
      (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _)
      (fun idx =>
        let j₀ := idx / 3
        let r₀ := idx % 3
        if S ≤ j₀ ∧ j₀ < S + n then
          if r₀ = 0 then false
          else if r₀ = 1 then !(x.getD (j₀ - S) false)
          else x.getD (j₀ - S) false
        else decide (r₀ = 0))
      x b₀ (List.range (3 * tblWidth S))
      (fun b idx _ hb => by
        rw [emit_eval]
        unfold initCellGate
        dsimp only
        split
        · rename_i hrange
          split
          · rfl
          · split
            · simp only [evalGate]
              rw [init_env_getD n x b hb.1 (idx / 3 - S) (by omega)]
            · simp only [evalGate]
              rw [init_env_getD n x b hb.1 (idx / 3 - S) (by omega)]
        · rfl)
      b₀ (extends_refl b₀) (List.range (3 * tblWidth S)) (fun _ ha => ha)
      (3 * j + symIdx s) hidx_lt 0
    rw [hev, range_getD (3 * tblWidth S) (3 * j + symIdx s) (by omega)]
    have hdiv : (3 * j + symIdx s) / 3 = j := by
      rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hs, Nat.add_zero]
    have hmod : (3 * j + symIdx s) % 3 = symIdx s := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    dsimp only
    rw [hdiv, hmod]
    simp only [initConfig, zipperCell_initTape]
    by_cases h1 : j < S
    · have hnot : ¬ (S ≤ j ∧ j < S + n) := by omega
      simp only [hnot, h1, ↓reduceIte]
      cases s with
      | blank => rfl
      | bit b => cases b <;> rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j < S + n
      · have hrange : S ≤ j ∧ j < S + n := ⟨by omega, h2⟩
        simp only [hrange]
        have hget : bitstringSymAt x (j - S) = .bit (x.getD (j - S) false) := by
          unfold bitstringSymAt
          have hlt : j - S < x.length := by omega
          simp [List.getD, hlt]
        rw [hget]
        cases s with
        | blank => simp [symIdx]
        | bit b =>
          cases hb : x.getD (j - S) false <;> cases b <;> simp [symIdx]
      · have hnot : ¬ (S ≤ j ∧ j < S + n) := by omega
        simp only [hnot, ↓reduceIte]
        have hget : bitstringSymAt x (j - S) = .blank := by
          unfold bitstringSymAt
          have hnone : x[j - S]? = none := List.getElem?_eq_none (by omega)
          simp [hnone]
        rw [hget]
        cases s with
        | blank => rfl
        | bit b => cases b <;> rfl
  · intro j hj
    have hj_lt : j < (List.range (tblWidth S)).length := by rw [List.length_range]; exact hj
    have hmem : r₂.2.getD j 0 ∈ r₂.2 := by
      have hlen : j < r₂.2.length := by rw [emitList_length]; exact hj_lt
      simp [List.getD, hlen]
    have hw_lt : r₂.2.getD j 0 < r₂.1.nextWire :=
      emitList_wires_lt _ (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _) _ _ _ hmem
    unfold LayerWires.head
    dsimp only
    rw [extends_eval_eq he23 x _ hw_lt]
    have hev := emitList_getD_eval (fun b k => emit b (.const (decide (k = S))))
      (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _)
      (fun k => decide (k = S)) x r₁.1 (List.range (tblWidth S))
      (fun b k _ _ => by rw [emit_eval]; rfl)
      r₁.1 (extends_refl r₁.1) (List.range (tblWidth S)) (fun _ ha => ha) j hj_lt 0
    rw [hev, range_getD (tblWidth S) j hj]
    by_cases heq : j = S
    · subst heq; simp
    · have hne : S ≠ j := Ne.symm heq
      simp [heq, hne]
  · intro q hq
    have hq_lt : q < (List.range M.numStates).length := by rw [List.length_range]; exact hq
    unfold LayerWires.state
    dsimp only
    have hev := emitList_getD_eval (fun b k => emit b (.const (decide (k = M.start.val))))
      (fun b _ => emit_extends b _) (fun b _ => emit_wire_lt b _)
      (fun k => decide (k = M.start.val)) x r₂.1 (List.range M.numStates)
      (fun b k _ _ => by rw [emit_eval]; rfl)
      r₂.1 (extends_refl r₂.1) (List.range M.numStates) (fun _ ha => ha) q hq_lt 0
    rw [hev, range_getD M.numStates q hq]
    simp only [initConfig]
    by_cases heq : q = M.start.val
    · subst heq; simp
    · have hne : M.start.val ≠ q := Ne.symm heq
      simp [heq, hne]

/-! ### Single-Step Transition Layer (`t → t + 1`) -/

/-- Triples `(head j, state q, cell j s)` that write symbol `s'` at column `j`. -/
def cellWriteTriples (M : DTM) (prev : LayerWires) (j : Nat) (s' : TapeSymbol) :
    List (Nat × Nat × Nat) :=
  (List.finRange M.numStates).flatMap fun q =>
    allSyms.filterMap fun s =>
      if (effTrans M q s).2.1 = s' then
        some (prev.head j, prev.state q.val, prev.cell j s)
      else none

/-- Triples `(head j, state q, cell j s)` that move the head into column `j'`. -/
def headMoveTriples (M : DTM) (S : Nat) (prev : LayerWires) (j' : Nat) :
    List (Nat × Nat × Nat) :=
  (List.range (tblWidth S)).flatMap fun j =>
    (List.finRange M.numStates).flatMap fun q =>
      allSyms.filterMap fun s =>
        if 0 < j ∧ j < 2 * S ∧ movePos j (effTrans M q s).2.2 = j' then
          some (prev.head j, prev.state q.val, prev.cell j s)
        else none

/-- Triples `(head j, state q, cell j s)` that transition into control state `q'`. -/
def stateNextTriples (M : DTM) (S : Nat) (prev : LayerWires) (q' : Nat) :
    List (Nat × Nat × Nat) :=
  (List.range (tblWidth S)).flatMap fun j =>
    (List.finRange M.numStates).flatMap fun q =>
      allSyms.filterMap fun s =>
        if (effTrans M q s).1.val = q' then
          some (prev.head j, prev.state q.val, prev.cell j s)
        else none

/-- Emit wire for `next.cell (idx / 3) (symOfIdx (idx % 3))`. -/
def emitCellNext (M : DTM) (prev : LayerWires) (b : CBuilder) (idx : Nat) : CBuilder × Nat :=
  let j := idx / 3
  let s' := symOfIdx (idx % 3)
  let (b₁, nh) := emit b (.not (prev.head j))
  let (b₂, fr) := emit b₁ (.and nh (prev.cell j s'))
  let (b₃, wr) := emitOrAnd3 b₂ (cellWriteTriples M prev j s')
  emit b₃ (.or fr wr)

/-- Emit one complete time-step transition layer from `prev` to `next`. -/
def emitLayerStep (M : DTM) (S : Nat) (b : CBuilder) (prev : LayerWires) : CBuilder × LayerWires :=
  let W := tblWidth S
  let (b₁, cws) := emitList (emitCellNext M prev) b (List.range (3 * W))
  let (b₂, hws) := emitList (fun b' j' => emitOrAnd3 b' (headMoveTriples M S prev j')) b₁ (List.range W)
  let (b₃, sws) := emitList (fun b' q' => emitOrAnd3 b' (stateNextTriples M S prev q')) b₂ (List.range M.numStates)
  (b₃, { cellWires := cws, headWires := hws, stateWires := sws })

/-- Upper bound on the number of gates added by one call to `emitLayerStep M S`. -/
def stepGateBudget (M : DTM) (S : Nat) : Nat :=
  let W := tblWidth S
  let Q := M.numStates
  3 * W * (9 * Q + 4) + W * (9 * W * Q + 1) + Q * (9 * W * Q + 1)

private theorem cellWriteTriples_length_le (M : DTM) (prev : LayerWires) (j : Nat) (s' : TapeSymbol) :
    (cellWriteTriples M prev j s').length ≤ 3 * M.numStates := by
  unfold cellWriteTriples
  have h := list_length_flatMap_le (List.finRange M.numStates)
    (fun q => allSyms.filterMap fun s =>
      if (effTrans M q s).2.1 = s' then some (prev.head j, prev.state q.val, prev.cell j s) else none)
    3 (fun q _ => by
      have h1 := list_length_filterMap_le allSyms
        (fun s => if (effTrans M q s).2.1 = s' then some (prev.head j, prev.state q.val, prev.cell j s) else none)
      simpa [allSyms] using h1)
  rw [List.length_finRange] at h
  omega

private theorem headMoveTriples_length_le (M : DTM) (S : Nat) (prev : LayerWires) (j' : Nat) :
    (headMoveTriples M S prev j').length ≤ 3 * tblWidth S * M.numStates := by
  unfold headMoveTriples
  have h := list_length_flatMap_le (List.range (tblWidth S))
    (fun j => (List.finRange M.numStates).flatMap fun q =>
      allSyms.filterMap fun s =>
        if 0 < j ∧ j < 2 * S ∧ movePos j (effTrans M q s).2.2 = j' then
          some (prev.head j, prev.state q.val, prev.cell j s)
        else none)
    (3 * M.numStates)
    (fun j _ => by
      have h1 := list_length_flatMap_le (List.finRange M.numStates)
        (fun q => allSyms.filterMap fun s =>
          if 0 < j ∧ j < 2 * S ∧ movePos j (effTrans M q s).2.2 = j' then
            some (prev.head j, prev.state q.val, prev.cell j s)
          else none)
        3 (fun q _ => by
          have h2 := list_length_filterMap_le allSyms
            (fun s => if 0 < j ∧ j < 2 * S ∧ movePos j (effTrans M q s).2.2 = j' then
              some (prev.head j, prev.state q.val, prev.cell j s) else none)
          simpa [allSyms] using h2)
      rw [List.length_finRange] at h1
      omega)
  rw [List.length_range] at h
  have hmul : tblWidth S * (3 * M.numStates) = 3 * tblWidth S * M.numStates := by
    rw [← Nat.mul_assoc, Nat.mul_comm (tblWidth S) 3]
  omega

private theorem stateNextTriples_length_le (M : DTM) (S : Nat) (prev : LayerWires) (q' : Nat) :
    (stateNextTriples M S prev q').length ≤ 3 * tblWidth S * M.numStates := by
  unfold stateNextTriples
  have h := list_length_flatMap_le (List.range (tblWidth S))
    (fun j => (List.finRange M.numStates).flatMap fun q =>
      allSyms.filterMap fun s =>
        if (effTrans M q s).1.val = q' then
          some (prev.head j, prev.state q.val, prev.cell j s)
        else none)
    (3 * M.numStates)
    (fun j _ => by
      have h1 := list_length_flatMap_le (List.finRange M.numStates)
        (fun q => allSyms.filterMap fun s =>
          if (effTrans M q s).1.val = q' then
            some (prev.head j, prev.state q.val, prev.cell j s)
          else none)
        3 (fun q _ => by
          have h2 := list_length_filterMap_le allSyms
            (fun s => if (effTrans M q s).1.val = q' then
              some (prev.head j, prev.state q.val, prev.cell j s) else none)
          simpa [allSyms] using h2)
      rw [List.length_finRange] at h1
      omega)
  rw [List.length_range] at h
  have hmul : tblWidth S * (3 * M.numStates) = 3 * tblWidth S * M.numStates := by
    rw [← Nat.mul_assoc, Nat.mul_comm (tblWidth S) 3]
  omega

private theorem emitCellNext_extends (M : DTM) (prev : LayerWires) (b : CBuilder) (idx : Nat) :
    Extends b (emitCellNext M prev b idx).1 :=
  extends_trans (emit_extends b _)
    (extends_trans (emit_extends _ _)
      (extends_trans (emitOrAnd3_extends _ _) (emit_extends _ _)))

private theorem emitCellNext_wire_lt (M : DTM) (prev : LayerWires) (b : CBuilder) (idx : Nat) :
    (emitCellNext M prev b idx).2 < (emitCellNext M prev b idx).1.nextWire :=
  emit_wire_lt _ _

private theorem emitCellNext_size_le (M : DTM) (prev : LayerWires) (b : CBuilder) (idx : Nat) :
    (emitCellNext M prev b idx).1.gates.length ≤ b.gates.length + (9 * M.numStates + 4) := by
  unfold emitCellNext
  dsimp only
  rw [emit_size]
  have h1 := emitOrAnd3_size_le (emit (emit b (.not (prev.head (idx / 3)))).1
    (.and (emit b (.not (prev.head (idx / 3)))).2 (prev.cell (idx / 3) (symOfIdx (idx % 3))))).1
    (cellWriteTriples M prev (idx / 3) (symOfIdx (idx % 3)))
  rw [emit_size, emit_size] at h1
  have h2 := cellWriteTriples_length_le M prev (idx / 3) (symOfIdx (idx % 3))
  omega

theorem emitLayerStep_extends (M : DTM) (S : Nat) (b : CBuilder) (prev : LayerWires) :
    Extends b (emitLayerStep M S b prev).1 := by
  unfold emitLayerStep
  dsimp only
  exact extends_trans
    (emitList_extends _ (emitCellNext_extends M prev) b _)
    (extends_trans
      (emitList_extends _ (fun b' j' => emitOrAnd3_extends b' _) _ _)
      (emitList_extends _ (fun b' q' => emitOrAnd3_extends b' _) _ _))

theorem emitLayerStep_size_le (M : DTM) (S : Nat) (b : CBuilder) (prev : LayerWires) :
    (emitLayerStep M S b prev).1.gates.length ≤ b.gates.length + stepGateBudget M S := by
  unfold emitLayerStep stepGateBudget
  dsimp only
  let r₁ := emitList (emitCellNext M prev) b (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b' j' => emitOrAnd3 b' (headMoveTriples M S prev j')) r₁.1 (List.range (tblWidth S))
  have hmul9 : 3 * (3 * tblWidth S * M.numStates) = 9 * tblWidth S * M.numStates := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h1 := emitList_size_le (emitCellNext M prev) (9 * M.numStates + 4)
    (emitCellNext_size_le M prev) b (List.range (3 * tblWidth S))
  have h2 := emitList_size_le
    (fun b' j' => emitOrAnd3 b' (headMoveTriples M S prev j'))
    (9 * tblWidth S * M.numStates + 1)
    (fun b' j' => by
      have hs := emitOrAnd3_size_le b' (headMoveTriples M S prev j')
      have hl := headMoveTriples_length_le M S prev j'
      omega)
    r₁.1 (List.range (tblWidth S))
  have h3 := emitList_size_le
    (fun b' q' => emitOrAnd3 b' (stateNextTriples M S prev q'))
    (9 * tblWidth S * M.numStates + 1)
    (fun b' q' => by
      have hs := emitOrAnd3_size_le b' (stateNextTriples M S prev q')
      have hl := stateNextTriples_length_le M S prev q'
      omega)
    r₂.1 (List.range M.numStates)
  dsimp only [r₁, r₂] at h2 h3
  simp only [List.length_range] at h1 h2 h3
  omega

theorem emitLayerStep_valid (M : DTM) (S : Nat) (b : CBuilder) (prev : LayerWires) :
    LayerValid M S (emitLayerStep M S b prev).1 (emitLayerStep M S b prev).2 := by
  unfold emitLayerStep
  dsimp only
  let r₁ := emitList (emitCellNext M prev) b (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b' j' => emitOrAnd3 b' (headMoveTriples M S prev j')) r₁.1 (List.range (tblWidth S))
  let r₃ := emitList (fun b' q' => emitOrAnd3 b' (stateNextTriples M S prev q')) r₂.1 (List.range M.numStates)
  change LayerValid M S r₃.1 { cellWires := r₁.2, headWires := r₂.2, stateWires := r₃.2 }
  have he12 : Extends r₁.1 r₂.1 := emitList_extends _ (fun b' _ => emitOrAnd3_extends b' _) _ _
  have he23 : Extends r₂.1 r₃.1 := emitList_extends _ (fun b' _ => emitOrAnd3_extends b' _) _ _
  have he13 : Extends r₁.1 r₃.1 := extends_trans he12 he23
  refine ⟨?_, ?_, ?_⟩
  · intro j hj s
    have hidx : 3 * j + symIdx s < r₁.2.length := by
      rw [emitList_length, List.length_range]; have := symIdx_lt s; omega
    have hmem : r₁.2.getD (3 * j + symIdx s) 0 ∈ r₁.2 := by simp [List.getD, hidx]
    exact Nat.lt_of_lt_of_le
      (emitList_wires_lt _ (emitCellNext_extends M prev) (emitCellNext_wire_lt M prev) _ _ _ hmem)
      (extends_nextWire_le he13)
  · intro j hj
    have hj' : j < r₂.2.length := by rw [emitList_length, List.length_range]; exact hj
    have hmem : r₂.2.getD j 0 ∈ r₂.2 := by simp [List.getD, hj']
    exact Nat.lt_of_lt_of_le
      (emitList_wires_lt _ (fun b' _ => emitOrAnd3_extends b' _) (fun b' _ => emitOrAnd3_wire_lt b' _) _ _ _ hmem)
      (extends_nextWire_le he23)
  · intro q hq
    have hq' : q < r₃.2.length := by rw [emitList_length, List.length_range]; exact hq
    have hmem : r₃.2.getD q 0 ∈ r₃.2 := by simp [List.getD, hq']
    exact emitList_wires_lt _ (fun b' _ => emitOrAnd3_extends b' _) (fun b' _ => emitOrAnd3_wire_lt b' _) _ _ _ hmem

theorem emitLayerStep_matches (M : DTM) (S t : Nat) (x : Bitstring)
    (b : CBuilder) (prev : LayerWires)
    (ht : t < S)
    (hv : LayerValid M S b prev)
    (hm : LayerMatches M S t x b prev) :
    LayerMatches M S (t + 1) x (emitLayerStep M S b prev).1 (emitLayerStep M S b prev).2 := by
  let cfg := (runWithPos M (initConfig M x) S t).1
  let h := (runWithPos M (initConfig M x) S t).2
  have hbd := runWithPos_bounds M (initConfig M x) S t (by omega)
  have hhW : h < tblWidth S := by unfold tblWidth; omega
  have hhInt : 0 < h ∧ h < 2 * S := by omega
  have hpos : (effTrans M cfg.state cfg.tape.head).2.2 = .left → 0 < h := fun _ => hhInt.1
  have hheadCell : zipperCell cfg.tape h h = cfg.tape.head := by
    unfold zipperCell; simp
  unfold emitLayerStep
  dsimp only
  let r₁ := emitList (emitCellNext M prev) b (List.range (3 * tblWidth S))
  let r₂ := emitList (fun b' j' => emitOrAnd3 b' (headMoveTriples M S prev j')) r₁.1 (List.range (tblWidth S))
  let r₃ := emitList (fun b' q' => emitOrAnd3 b' (stateNextTriples M S prev q')) r₂.1 (List.range M.numStates)
  change LayerMatches M S (t + 1) x r₃.1 { cellWires := r₁.2, headWires := r₂.2, stateWires := r₃.2 }
  have he01 : Extends b r₁.1 := emitList_extends _ (emitCellNext_extends M prev) b _
  have he12 : Extends r₁.1 r₂.1 := emitList_extends _ (fun b' _ => emitOrAnd3_extends b' _) _ _
  have he23 : Extends r₂.1 r₃.1 := emitList_extends _ (fun b' _ => emitOrAnd3_extends b' _) _ _
  have he13 : Extends r₁.1 r₃.1 := extends_trans he12 he23
  have he02 : Extends b r₂.1 := extends_trans he01 he12
  refine ⟨?_, ?_, ?_⟩
  · -- Next cell wires
    intro j hj s'
    have hs' : symIdx s' < 3 := symIdx_lt s'
    have hidx_lt : 3 * j + symIdx s' < (List.range (3 * tblWidth S)).length := by
      rw [List.length_range]; omega
    have hmem : r₁.2.getD (3 * j + symIdx s') 0 ∈ r₁.2 := by
      have hlen : 3 * j + symIdx s' < r₁.2.length := by rw [emitList_length]; exact hidx_lt
      simp [List.getD, hlen]
    have hw_lt : r₁.2.getD (3 * j + symIdx s') 0 < r₁.1.nextWire :=
      emitList_wires_lt _ (emitCellNext_extends M prev) (emitCellNext_wire_lt M prev) _ _ _ hmem
    unfold LayerWires.cell
    dsimp only
    rw [extends_eval_eq he13 x _ hw_lt]
    have hev := emitList_getD_eval (emitCellNext M prev)
      (emitCellNext_extends M prev) (emitCellNext_wire_lt M prev)
      (fun idx =>
        decide (zipperCell (runWithPos M (initConfig M x) S (t + 1)).1.tape
          (runWithPos M (initConfig M x) S (t + 1)).2 (idx / 3) = symOfIdx (idx % 3)))
      x b (List.range (3 * tblWidth S))
      (fun b' idx hidx_mem hb => by
        have hj₀ : idx / 3 < tblWidth S := by
          have := List.mem_range.mp hidx_mem
          omega
        let j₀ := idx / 3
        let s₀ := symOfIdx (idx % 3)
        unfold emitCellNext
        dsimp only
        have hcell_lt : prev.cell j₀ s₀ < b'.nextWire :=
          Nat.lt_of_lt_of_le (hv.1 j₀ hj₀ s₀) (extends_nextWire_le hb)
        let b₁ := (emit b' (.not (prev.head j₀))).1
        let nh := (emit b' (.not (prev.head j₀))).2
        let b₂ := (emit b₁ (.and nh (prev.cell j₀ s₀))).1
        let fr := (emit b₁ (.and nh (prev.cell j₀ s₀))).2
        have he_b'1 : Extends b' b₁ := emit_extends b' _
        have he_12 : Extends b₁ b₂ := emit_extends b₁ _
        have he_b2 : Extends b b₂ := extends_trans hb (extends_trans he_b'1 he_12)
        have he_23 : Extends b₂ (emitOrAnd3 b₂ (cellWriteTriples M prev j₀ s₀)).1 :=
          emitOrAnd3_extends b₂ _
        rw [emit_eval]
        simp only [evalGate]
        rw [extends_eval_eq he_23 x fr (emit_wire_lt b₁ _)]
        have hfr : (b₂.eval x).getD fr false =
            (!(decide (h = j₀)) && decide (zipperCell cfg.tape h j₀ = s₀)) := by
          rw [emit_eval]
          simp only [evalGate]
          rw [emit_eval, extends_eval_eq he_b'1 x (prev.cell j₀ s₀) hcell_lt]
          simp only [evalGate]
          rw [extends_eval_eq hb x (prev.head j₀) (hv.2.1 j₀ hj₀),
              extends_eval_eq hb x (prev.cell j₀ s₀) (hv.1 j₀ hj₀ s₀),
              hm.2.1 j₀ hj₀, hm.1 j₀ hj₀ s₀]
        have htr_valid : ∀ tr ∈ cellWriteTriples M prev j₀ s₀,
            tr.1 < b₂.nextWire ∧ tr.2.1 < b₂.nextWire ∧ tr.2.2 < b₂.nextWire := by
          intro tr htr
          unfold cellWriteTriples at htr
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨q, _, htr⟩
          rw [List.mem_filterMap] at htr
          rcases htr with ⟨s, _, htr⟩
          split at htr
          · cases htr
            exact ⟨Nat.lt_of_lt_of_le (hv.2.1 j₀ hj₀) (extends_nextWire_le he_b2),
                   Nat.lt_of_lt_of_le (hv.2.2 q.val q.isLt) (extends_nextWire_le he_b2),
                   Nat.lt_of_lt_of_le (hv.1 j₀ hj₀ s) (extends_nextWire_le he_b2)⟩
          · cases htr
        rw [hfr, emitOrAnd3_eval b₂ (cellWriteTriples M prev j₀ s₀) x htr_valid]
        simp only [runWithPos, stepConfig_eq_effTrans]
        rw [zipperCell_moveTape _ _ _ _ _ hpos]
        by_cases hjh : idx / 3 = h
        · have hjeq : h = j₀ := hjh.symm
          simp only [hjh, hjeq, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true]
          constructor
          · rintro ⟨tr, htr, hval⟩
            unfold cellWriteTriples at htr
            rw [List.mem_flatMap] at htr
            rcases htr with ⟨q, _, htr⟩
            rw [List.mem_filterMap] at htr
            rcases htr with ⟨s, _, htr⟩
            split at htr
            · rename_i hw_eq
              cases htr
              rw [extends_eval_eq he_b2 x _ (hv.2.1 j₀ hj₀),
                  extends_eval_eq he_b2 x _ (hv.2.2 q.val q.isLt),
                  extends_eval_eq he_b2 x _ (hv.1 j₀ hj₀ s),
                  hm.2.1 j₀ hj₀, hm.2.2 q.val q.isLt, hm.1 j₀ hj₀ s] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              rcases hval with ⟨⟨_, hq_eq⟩, hs_eq⟩
              have hqFin : cfg.state = q := Fin.ext hq_eq
              have hsHead : cfg.tape.head = s := by
                rw [← hjeq] at hs_eq
                exact hheadCell.symm.trans hs_eq
              apply decide_eq_true
              change (effTrans M cfg.state cfg.tape.head).2.1 = s₀
              rw [hqFin, hsHead, hw_eq]
            · cases htr
          · intro hdec
            have hw_eq : (effTrans M cfg.state cfg.tape.head).2.1 = s₀ :=
              of_decide_eq_true hdec
            refine ⟨(prev.head j₀, prev.state cfg.state.val, prev.cell j₀ cfg.tape.head), ?_, ?_⟩
            · unfold cellWriteTriples
              rw [List.mem_flatMap]
              refine ⟨cfg.state, List.mem_finRange cfg.state, ?_⟩
              rw [List.mem_filterMap]
              refine ⟨cfg.tape.head, mem_allSyms cfg.tape.head, ?_⟩
              simp [hw_eq]
            · rw [extends_eval_eq he_b2 x _ (hv.2.1 j₀ hj₀),
                  extends_eval_eq he_b2 x _ (hv.2.2 cfg.state.val cfg.state.isLt),
                  extends_eval_eq he_b2 x _ (hv.1 j₀ hj₀ cfg.tape.head),
                  hm.2.1 j₀ hj₀, hm.2.2 cfg.state.val cfg.state.isLt, hm.1 j₀ hj₀ cfg.tape.head]
              simp only [← hjeq]
              simp [cfg, h, zipperCell]
        · have hne : h ≠ j₀ := Ne.symm hjh
          have hwr_false :
              (cellWriteTriples M prev j₀ s₀).any (fun tr =>
                (b₂.eval x).getD tr.1 false && (b₂.eval x).getD tr.2.1 false && (b₂.eval x).getD tr.2.2 false) =
              false := by
            cases hval : (cellWriteTriples M prev j₀ s₀).any (fun tr =>
                (b₂.eval x).getD tr.1 false && (b₂.eval x).getD tr.2.1 false && (b₂.eval x).getD tr.2.2 false)
            · rfl
            · exfalso
              rw [List.any_eq_true] at hval
              rcases hval with ⟨tr, htr, htval⟩
              unfold cellWriteTriples at htr
              rw [List.mem_flatMap] at htr
              rcases htr with ⟨q, _, htr⟩
              rw [List.mem_filterMap] at htr
              rcases htr with ⟨s, _, htr⟩
              split at htr
              · cases htr
                rw [extends_eval_eq he_b2 x _ (hv.2.1 j₀ hj₀), hm.2.1 j₀ hj₀] at htval
                simp only [Bool.and_eq_true, decide_eq_true_eq] at htval
                exact hne htval.1.1
              · cases htr
          rw [hwr_false, Bool.or_false]
          simp [hjh, hne, j₀, s₀, cfg, h])
      b (extends_refl b) (List.range (3 * tblWidth S)) (fun _ ha => ha)
      (3 * j + symIdx s') hidx_lt 0
    rw [hev, range_getD (3 * tblWidth S) (3 * j + symIdx s') (by omega)]
    have hdiv : (3 * j + symIdx s') / 3 = j := by
      rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hs', Nat.add_zero]
    have hmod : (3 * j + symIdx s') % 3 = symIdx s' := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
    rw [hdiv, hmod, symOfIdx_symIdx]
    rfl
  · -- Next head wires
    intro j' hj'
    have hj'_lt : j' < (List.range (tblWidth S)).length := by rw [List.length_range]; exact hj'
    have hmem : r₂.2.getD j' 0 ∈ r₂.2 := by
      have hlen : j' < r₂.2.length := by rw [emitList_length]; exact hj'_lt
      simp [List.getD, hlen]
    have hw_lt : r₂.2.getD j' 0 < r₂.1.nextWire :=
      emitList_wires_lt _ (fun b' _ => emitOrAnd3_extends b' _) (fun b' _ => emitOrAnd3_wire_lt b' _) _ _ _ hmem
    unfold LayerWires.head
    dsimp only
    rw [extends_eval_eq he23 x _ hw_lt]
    have hev := emitList_getD_eval
      (fun b' k => emitOrAnd3 b' (headMoveTriples M S prev k))
      (fun b' _ => emitOrAnd3_extends b' _) (fun b' _ => emitOrAnd3_wire_lt b' _)
      (fun k => decide ((runWithPos M (initConfig M x) S (t + 1)).2 = k))
      x r₁.1 (List.range (tblWidth S))
      (fun b' k _ hb => by
        have he_bb' : Extends b b' := extends_trans he01 hb
        have htr_valid : ∀ tr ∈ headMoveTriples M S prev k,
            tr.1 < b'.nextWire ∧ tr.2.1 < b'.nextWire ∧ tr.2.2 < b'.nextWire := by
          intro tr htr
          unfold headMoveTriples at htr
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨j₀, hj₀, htr⟩
          have hj₀W : j₀ < tblWidth S := List.mem_range.mp hj₀
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨q, _, htr⟩
          rw [List.mem_filterMap] at htr
          rcases htr with ⟨s, _, htr⟩
          split at htr
          · cases htr
            exact ⟨Nat.lt_of_lt_of_le (hv.2.1 j₀ hj₀W) (extends_nextWire_le he_bb'),
                   Nat.lt_of_lt_of_le (hv.2.2 q.val q.isLt) (extends_nextWire_le he_bb'),
                   Nat.lt_of_lt_of_le (hv.1 j₀ hj₀W s) (extends_nextWire_le he_bb')⟩
          · cases htr
        rw [emitOrAnd3_eval b' (headMoveTriples M S prev k) x htr_valid]
        simp only [runWithPos]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨tr, htr, hval⟩
          unfold headMoveTriples at htr
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨j₀, hj₀, htr⟩
          have hj₀W : j₀ < tblWidth S := List.mem_range.mp hj₀
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨q, _, htr⟩
          rw [List.mem_filterMap] at htr
          rcases htr with ⟨s, _, htr⟩
          split at htr
          · rename_i hcond
            cases htr
            rw [extends_eval_eq he_bb' x _ (hv.2.1 j₀ hj₀W),
                extends_eval_eq he_bb' x _ (hv.2.2 q.val q.isLt),
                extends_eval_eq he_bb' x _ (hv.1 j₀ hj₀W s),
                hm.2.1 j₀ hj₀W, hm.2.2 q.val q.isLt, hm.1 j₀ hj₀W s] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
            rcases hval with ⟨⟨hj_eq, hq_eq⟩, hs_eq⟩
            subst hj_eq
            have hqFin : cfg.state = q := Fin.ext hq_eq
            have hsHead : cfg.tape.head = s := hheadCell.symm.trans hs_eq
            apply decide_eq_true
            change movePos h (effTrans M cfg.state cfg.tape.head).2.2 = k
            rw [hqFin, hsHead]
            exact hcond.2.2
          · cases htr
        · intro hdec
          have hm_eq : movePos h (effTrans M cfg.state cfg.tape.head).2.2 = k :=
            of_decide_eq_true hdec
          refine ⟨(prev.head h, prev.state cfg.state.val, prev.cell h cfg.tape.head), ?_, ?_⟩
          · unfold headMoveTriples
            rw [List.mem_flatMap]
            refine ⟨h, List.mem_range.mpr hhW, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨cfg.state, List.mem_finRange cfg.state, ?_⟩
            rw [List.mem_filterMap]
            refine ⟨cfg.tape.head, mem_allSyms cfg.tape.head, ?_⟩
            simp [hhInt.1, hhInt.2, hm_eq]
          · rw [extends_eval_eq he_bb' x _ (hv.2.1 h hhW),
                extends_eval_eq he_bb' x _ (hv.2.2 cfg.state.val cfg.state.isLt),
                extends_eval_eq he_bb' x _ (hv.1 h hhW cfg.tape.head),
                hm.2.1 h hhW, hm.2.2 cfg.state.val cfg.state.isLt, hm.1 h hhW cfg.tape.head,
                hheadCell]
            simp [cfg, h])
      r₁.1 (extends_refl r₁.1) (List.range (tblWidth S)) (fun _ ha => ha) j' hj'_lt 0
    rw [hev, range_getD (tblWidth S) j' hj']
    rfl
  · -- Next state wires
    intro q' hq'
    have hq'_lt : q' < (List.range M.numStates).length := by rw [List.length_range]; exact hq'
    unfold LayerWires.state
    dsimp only
    have hev := emitList_getD_eval
      (fun b' k => emitOrAnd3 b' (stateNextTriples M S prev k))
      (fun b' _ => emitOrAnd3_extends b' _) (fun b' _ => emitOrAnd3_wire_lt b' _)
      (fun k => decide ((runWithPos M (initConfig M x) S (t + 1)).1.state.val = k))
      x r₂.1 (List.range M.numStates)
      (fun b' k _ hb => by
        have he_bb' : Extends b b' := extends_trans he02 hb
        have htr_valid : ∀ tr ∈ stateNextTriples M S prev k,
            tr.1 < b'.nextWire ∧ tr.2.1 < b'.nextWire ∧ tr.2.2 < b'.nextWire := by
          intro tr htr
          unfold stateNextTriples at htr
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨j₀, hj₀, htr⟩
          have hj₀W : j₀ < tblWidth S := List.mem_range.mp hj₀
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨q, _, htr⟩
          rw [List.mem_filterMap] at htr
          rcases htr with ⟨s, _, htr⟩
          split at htr
          · cases htr
            exact ⟨Nat.lt_of_lt_of_le (hv.2.1 j₀ hj₀W) (extends_nextWire_le he_bb'),
                   Nat.lt_of_lt_of_le (hv.2.2 q.val q.isLt) (extends_nextWire_le he_bb'),
                   Nat.lt_of_lt_of_le (hv.1 j₀ hj₀W s) (extends_nextWire_le he_bb')⟩
          · cases htr
        rw [emitOrAnd3_eval b' (stateNextTriples M S prev k) x htr_valid]
        simp only [runWithPos, stepConfig_eq_effTrans]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨tr, htr, hval⟩
          unfold stateNextTriples at htr
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨j₀, hj₀, htr⟩
          have hj₀W : j₀ < tblWidth S := List.mem_range.mp hj₀
          rw [List.mem_flatMap] at htr
          rcases htr with ⟨q, _, htr⟩
          rw [List.mem_filterMap] at htr
          rcases htr with ⟨s, _, htr⟩
          split at htr
          · rename_i hq_next
            cases htr
            rw [extends_eval_eq he_bb' x _ (hv.2.1 j₀ hj₀W),
                extends_eval_eq he_bb' x _ (hv.2.2 q.val q.isLt),
                extends_eval_eq he_bb' x _ (hv.1 j₀ hj₀W s),
                hm.2.1 j₀ hj₀W, hm.2.2 q.val q.isLt, hm.1 j₀ hj₀W s] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
            rcases hval with ⟨⟨hj_eq, hq_eq⟩, hs_eq⟩
            subst hj_eq
            have hqFin : cfg.state = q := Fin.ext hq_eq
            have hsHead : cfg.tape.head = s := hheadCell.symm.trans hs_eq
            apply decide_eq_true
            change (effTrans M cfg.state cfg.tape.head).1.val = k
            rw [hqFin, hsHead, hq_next]
          · cases htr
        · intro hdec
          have hq_next : (effTrans M cfg.state cfg.tape.head).1.val = k :=
            of_decide_eq_true hdec
          refine ⟨(prev.head h, prev.state cfg.state.val, prev.cell h cfg.tape.head), ?_, ?_⟩
          · unfold stateNextTriples
            rw [List.mem_flatMap]
            refine ⟨h, List.mem_range.mpr hhW, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨cfg.state, List.mem_finRange cfg.state, ?_⟩
            rw [List.mem_filterMap]
            refine ⟨cfg.tape.head, mem_allSyms cfg.tape.head, ?_⟩
            simp [hq_next]
          · rw [extends_eval_eq he_bb' x _ (hv.2.1 h hhW),
                extends_eval_eq he_bb' x _ (hv.2.2 cfg.state.val cfg.state.isLt),
                extends_eval_eq he_bb' x _ (hv.1 h hhW cfg.tape.head),
                hm.2.1 h hhW, hm.2.2 cfg.state.val cfg.state.isLt, hm.1 h hhW cfg.tape.head,
                hheadCell]
            simp [cfg, h])
      r₂.1 (extends_refl r₂.1) (List.range M.numStates) (fun _ ha => ha) q' hq'_lt 0
    rw [hev, range_getD M.numStates q' hq']
    rfl

/-! ### Multi-Step Circuit Compiler & `P ⊆ P/poly` -/

/-- Iterate `emitLayerStep` for `t` steps starting from `(b, L)`. -/
def emitLayers (M : DTM) (S : Nat) : Nat → CBuilder → LayerWires → CBuilder × LayerWires
  | 0, b, L => (b, L)
  | t + 1, b, L =>
    let (b₁, L₁) := emitLayers M S t b L
    emitLayerStep M S b₁ L₁

theorem emitLayers_extends (M : DTM) (S : Nat) :
    ∀ (t : Nat) (b : CBuilder) (L : LayerWires), Extends b (emitLayers M S t b L).1
  | 0, b, _ => extends_refl b
  | t + 1, b, L =>
    extends_trans (emitLayers_extends M S t b L) (emitLayerStep_extends M S _ _)

theorem emitLayers_size_le (M : DTM) (S : Nat) :
    ∀ (t : Nat) (b : CBuilder) (L : LayerWires),
      (emitLayers M S t b L).1.gates.length ≤ b.gates.length + t * stepGateBudget M S
  | 0, b, _ => by simp [emitLayers]
  | t + 1, b, L => by
    simp only [emitLayers]
    have h1 := emitLayers_size_le M S t b L
    have h2 := emitLayerStep_size_le M S (emitLayers M S t b L).1 (emitLayers M S t b L).2
    have hmul : (t + 1) * stepGateBudget M S = t * stepGateBudget M S + stepGateBudget M S :=
      Nat.succ_mul t (stepGateBudget M S)
    omega

theorem emitLayers_valid_and_matches (M : DTM) (S : Nat) (x : Bitstring)
    (b₀ : CBuilder) (L₀ : LayerWires)
    (hv₀ : LayerValid M S b₀ L₀)
    (hm₀ : LayerMatches M S 0 x b₀ L₀) :
    ∀ t ≤ S,
      LayerValid M S (emitLayers M S t b₀ L₀).1 (emitLayers M S t b₀ L₀).2 ∧
      LayerMatches M S t x (emitLayers M S t b₀ L₀).1 (emitLayers M S t b₀ L₀).2
  | 0, _ => ⟨hv₀, hm₀⟩
  | t + 1, ht => by
    have ih := emitLayers_valid_and_matches M S x b₀ L₀ hv₀ hm₀ t (by omega)
    simp only [emitLayers]
    exact ⟨emitLayerStep_valid M S _ _,
           emitLayerStep_matches M S t x _ _ (by omega) ih.1 ih.2⟩

/-- Explicit Boolean circuit simulating `S` steps of `M` on `n`-bit inputs. -/
def dtmCircuit (M : DTM) (S n : Nat) : Circuit n :=
  let (b₀, L₀) := emitInitLayer M S n
  let (bF, LF) := emitLayers M S S b₀ L₀
  { gates := bF.gates, output := LF.state M.accept.val }

theorem dtmCircuit_size_le (M : DTM) (S n : Nat) :
    circuitSize (dtmCircuit M S n) ≤ (4 * tblWidth S + M.numStates) + S * stepGateBudget M S := by
  unfold circuitSize dtmCircuit
  dsimp only
  have h0 := emitInitLayer_size M S n
  have hS := emitLayers_size_le M S S (emitInitLayer M S n).1 (emitInitLayer M S n).2
  omega

theorem dtmCircuit_eval (M : DTM) (S : Nat) (x : Bitstring) :
    evalCircuit (dtmCircuit M S x.length) x = acceptsIn M S x := by
  unfold evalCircuit dtmCircuit
  dsimp only
  let p₀ := emitInitLayer M S x.length
  let pF := emitLayers M S S p₀.1 p₀.2
  change (evalGates ((List.range x.length).map fun i => x.getD i false) pF.1.gates).getD
      (pF.2.state M.accept.val) false = acceptsIn M S x
  have hnum0 : p₀.1.numInputs = x.length := emitInitLayer_numInputs M S x.length
  have hnumF : pF.1.numInputs = x.length := (emitLayers_extends M S S p₀.1 p₀.2).1.trans hnum0
  have hvm := emitLayers_valid_and_matches M S x p₀.1 p₀.2
    (emitInitLayer_valid M S x.length) (emitInitLayer_matches M S x) S (Nat.le_refl S)
  have hst := hvm.2.2.2 M.accept.val M.accept.isLt
  have hev : (evalGates ((List.range x.length).map fun i => x.getD i false) pF.1.gates).getD
      (pF.2.state M.accept.val) false = (pF.1.eval x).getD (pF.2.state M.accept.val) false := by
    unfold CBuilder.eval
    rw [hnumF]
  rw [hev, hst, runWithPos_fst]
  unfold acceptsIn
  by_cases hacc : (runDTM M S (initConfig M x)).state = M.accept
  · simp [hacc]
  · have hval : (runDTM M S (initConfig M x)).state.val ≠ M.accept.val :=
      fun heq => hacc (Fin.ext heq)
    simp [hacc, hval]

/-- **Theorem (`P ⊆ P/poly`):** Every polynomial-time decidable language has a
polynomial-size Boolean circuit family. -/
theorem p_subset_ppoly {L : DecisionLanguage} (hP : InP L) : InPPoly L := by
  rcases hP with ⟨M, T, hPolyT, hDec⟩
  let Q := M.numStates
  let W : Nat → Nat := fun n => tblWidth (T n)
  have hPolyW : PolyBound W :=
    polyBound_add (polyBound_mul (polyBound_const 2) hPolyT) (polyBound_const 1)
  have hPolyStep : PolyBound (fun n => stepGateBudget M (T n)) := by
    unfold stepGateBudget
    exact polyBound_add
      (polyBound_add
        (polyBound_mul (polyBound_mul (polyBound_const 3) hPolyW) (polyBound_const (9 * Q + 4)))
        (polyBound_mul hPolyW
          (polyBound_add (polyBound_mul (polyBound_mul (polyBound_const 9) hPolyW) (polyBound_const Q))
            (polyBound_const 1))))
      (polyBound_mul (polyBound_const Q)
        (polyBound_add (polyBound_mul (polyBound_mul (polyBound_const 9) hPolyW) (polyBound_const Q))
          (polyBound_const 1)))
  let p : Nat → Nat := fun n => (4 * tblWidth (T n) + Q) + T n * stepGateBudget M (T n)
  have hPolyP : PolyBound p :=
    polyBound_add
      (polyBound_add (polyBound_mul (polyBound_const 4) hPolyW) (polyBound_const Q))
      (polyBound_mul hPolyT hPolyStep)
  refine ⟨fun n => dtmCircuit M (T n) n, p, hPolyP, ?_, ?_⟩
  · intro n
    exact dtmCircuit_size_le M (T n) n
  · intro x
    rw [dtmCircuit_eval M (T x.length) x]
    exact (hDec x).2

end Theory.Barriers.Circuits
