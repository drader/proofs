/-!
# Core Definitions — P vs NP (Deterministic Turing Machine Model)

Self-contained, transparent, and computable formalization of:
- Bitstrings and decision languages over `{0, 1}*` (`List Bool`)
- Single-tape Deterministic Turing Machines (`DTM`) with a zipper tape
- Polynomial time bounds (`PolyBound`)
- Complexity classes `InP` (deterministic polynomial-time deciders) and
  `InNP` (polynomial-time verifiers with polynomial-length certificates)

See `wiki/decisions/model-of-computation.md` for the rationale behind this model
and its planned equivalence bridge to Mathlib's `Turing.TM2ComputableInPolyTime`.
-/

namespace Core.Defs

/-- Binary input strings over `{0, 1}*`. -/
abbrev Bitstring := List Bool

/-- A decision problem (formal language over binary strings). -/
abbrev DecisionLanguage := Bitstring → Prop

/-- Tape alphabet: blank symbol or a single bit. -/
inductive TapeSymbol where
  | blank
  | bit (b : Bool)
  deriving DecidableEq, Repr

/-- Head movement direction. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Single-tape Deterministic Turing Machine with absorbing accept/reject states. -/
structure DTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  transition : Fin numStates → TapeSymbol → Fin numStates × TapeSymbol × Move

/-- Two-sided infinite tape represented as a zipper `(leftReversed, head, right)`. -/
structure Tape where
  left : List TapeSymbol
  head : TapeSymbol
  right : List TapeSymbol
  deriving DecidableEq, Repr

/-- Machine configuration: control state and tape contents. -/
structure Config (M : DTM) where
  state : Fin M.numStates
  tape : Tape

/-- Move the tape head after writing `sym`. -/
def moveTape (t : Tape) (sym : TapeSymbol) (m : Move) : Tape :=
  match m with
  | Move.stay => { t with head := sym }
  | Move.left =>
    match t.left with
    | [] => { left := [], head := TapeSymbol.blank, right := sym :: t.right }
    | l :: ls => { left := ls, head := l, right := sym :: t.right }
  | Move.right =>
    match t.right with
    | [] => { left := sym :: t.left, head := TapeSymbol.blank, right := [] }
    | r :: rs => { left := sym :: t.left, head := r, right := rs }

/-- Single deterministic step; `accept` and `reject` are absorbing halting states. -/
def stepConfig (M : DTM) (cfg : Config M) : Config M :=
  if cfg.state = M.accept ∨ cfg.state = M.reject then
    cfg
  else
    let (nextState, writeSym, dir) := M.transition cfg.state cfg.tape.head
    { state := nextState, tape := moveTape cfg.tape writeSym dir }

/-- Run `M` for `t` steps starting from configuration `cfg`. -/
def runDTM (M : DTM) : Nat → Config M → Config M
  | 0, cfg => cfg
  | t + 1, cfg => runDTM M t (stepConfig M cfg)

/-- Initial tape with input `x` placed at the head and extending to the right. -/
def initTape (x : Bitstring) : Tape :=
  match x with
  | [] => { left := [], head := TapeSymbol.blank, right := [] }
  | b :: bs => { left := [], head := TapeSymbol.bit b, right := bs.map TapeSymbol.bit }

/-- Initial configuration of `M` on input `x`. -/
def initConfig (M : DTM) (x : Bitstring) : Config M :=
  { state := M.start, tape := initTape x }

/-- Returns `true` iff `M` is in its `accept` state after `t` steps on input `x`. -/
def acceptsIn (M : DTM) (t : Nat) (x : Bitstring) : Bool :=
  (runDTM M t (initConfig M x)).state == M.accept

/-- Returns `true` iff `M` has reached `accept` or `reject` within `t` steps. -/
def haltsIn (M : DTM) (t : Nat) (x : Bitstring) : Bool :=
  let s := (runDTM M t (initConfig M x)).state
  s == M.accept || s == M.reject

/-- `M` decides language `L` within time bound `T`. -/
def DecidesInTime (M : DTM) (T : Nat → Nat) (L : DecisionLanguage) : Prop :=
  ∀ x : Bitstring,
    haltsIn M (T x.length) x = true ∧ (L x ↔ acceptsIn M (T x.length) x = true)

/-- A time or certificate-length function is bounded by a polynomial. -/
def PolyBound (T : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, T n ≤ c * (n ^ d + 1)

/-- Prefix-free linear-time pairing of input `x` and certificate `w`:
doubles each bit of `x`, appends delimiter `[false, true]`, then appends `w`. -/
def encodePair (x w : Bitstring) : Bitstring :=
  (x.flatMap fun b => [b, b]) ++ [false, true] ++ w

/-- Complexity class **P**: languages decidable by a deterministic TM in polynomial time. -/
def InP (L : DecisionLanguage) : Prop :=
  ∃ (M : DTM) (T : Nat → Nat), PolyBound T ∧ DecidesInTime M T L

/-- Complexity class **NP**: languages with a polynomial-time deterministic verifier
and polynomial-length certificates. -/
def InNP (L : DecisionLanguage) : Prop :=
  ∃ (V : DTM) (T p : Nat → Nat),
    PolyBound T ∧
    PolyBound p ∧
    (∀ x w : Bitstring, haltsIn V (T (encodePair x w).length) (encodePair x w) = true) ∧
    (∀ x : Bitstring,
      L x ↔ ∃ w : Bitstring,
        w.length ≤ p x.length ∧
        acceptsIn V (T (encodePair x w).length) (encodePair x w) = true)

end Core.Defs
