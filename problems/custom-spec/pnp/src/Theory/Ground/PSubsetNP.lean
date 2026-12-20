import Core.Defs
import Theory.Ground.Basic

/-!
# Ground Theory — P ⊆ NP

Proves that every language decidable in deterministic polynomial time (`InP`)
admits a polynomial-time deterministic verifier (`InNP`):

  `theorem p_subset_np {L : DecisionLanguage} (hL : InP L) : InNP L`

Given a deterministic decider `M` for `L` running in polynomial time `T`,
we construct a single-tape verifier `verifierDTM M` that:
1. Scans the prefix-free encoding `encodePair x w = dbl(x) ++ [false, true] ++ w`,
2. Erases the delimiter `[false, true]` and certificate `w` in linear time,
3. Compresses `dbl(x)` in place to `x` in quadratic time, leaving a tape
   observationally equivalent (`TapeEquiv`) to `initTape x`,
4. Hands control directly to an embedded copy of `M`.
-/

namespace Theory.Ground.PSubsetNP

open Core.Defs
open Theory.Ground.Basic

/-! ## Observational Tape Equivalence -/

/-- Read the `i`-th symbol from a half-tape, returning `blank` past the end. -/
def symAt : List TapeSymbol → Nat → TapeSymbol
  | [], _ => TapeSymbol.blank
  | s :: _, 0 => s
  | _ :: ss, i + 1 => symAt ss i

/-- Two tapes are equivalent if they have the same head symbol and agree on
all positions to the left and right (ignoring trailing blanks). -/
def TapeEquiv (t1 t2 : Tape) : Prop :=
  t1.head = t2.head ∧
  (∀ i : Nat, symAt t1.left i = symAt t2.left i) ∧
  (∀ i : Nat, symAt t1.right i = symAt t2.right i)

theorem symAt_blank_replicate :
    ∀ (k i : Nat), symAt (List.replicate k TapeSymbol.blank) i = TapeSymbol.blank
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, i + 1 => symAt_blank_replicate k i

theorem symAt_append_blanks :
    ∀ (xs : List TapeSymbol) (k i : Nat),
      symAt (xs ++ List.replicate k TapeSymbol.blank) i = symAt xs i
  | [], k, i => symAt_blank_replicate k i
  | _ :: _, _, 0 => rfl
  | _ :: xs, k, i + 1 => symAt_append_blanks xs k i

theorem moveTape_equiv (t1 t2 : Tape) (sym : TapeSymbol) (m : Move)
    (h : TapeEquiv t1 t2) :
    TapeEquiv (moveTape t1 sym m) (moveTape t2 sym m) := by
  rcases h with ⟨hH, hL, hR⟩
  cases m with
  | stay =>
    exact ⟨rfl, hL, hR⟩
  | left =>
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hL 0
      cases hl1 : t1.left <;> cases hl2 : t2.left <;>
        simp [moveTape, hl1, hl2, symAt] at h0 ⊢ <;> exact h0
    · intro i
      have hi := hL (i + 1)
      cases hl1 : t1.left <;> cases hl2 : t2.left <;>
        simp [moveTape, hl1, hl2, symAt] at hi ⊢ <;> exact hi
    · intro i
      cases hl1 : t1.left <;> cases hl2 : t2.left <;>
        cases i <;> simp [moveTape, hl1, hl2, symAt]
      all_goals exact hR _
  | right =>
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hR 0
      cases hr1 : t1.right <;> cases hr2 : t2.right <;>
        simp [moveTape, hr1, hr2, symAt] at h0 ⊢ <;> exact h0
    · intro i
      cases hr1 : t1.right <;> cases hr2 : t2.right <;>
        cases i <;> simp [moveTape, hr1, hr2, symAt]
      all_goals exact hL _
    · intro i
      have hi := hR (i + 1)
      cases hr1 : t1.right <;> cases hr2 : t2.right <;>
        simp [moveTape, hr1, hr2, symAt] at hi ⊢ <;> exact hi

/-! ## General `runDTM` Properties -/

theorem runDTM_add (M : DTM) :
    ∀ (a b : Nat) (cfg : Config M),
      runDTM M (a + b) cfg = runDTM M b (runDTM M a cfg)
  | 0, b, cfg => by simp [runDTM]
  | a + 1, b, cfg => by
    rw [Nat.succ_add]
    exact runDTM_add M a b (stepConfig M cfg)

theorem stepConfig_halted (M : DTM) (cfg : Config M)
    (h : cfg.state = M.accept ∨ cfg.state = M.reject) :
    stepConfig M cfg = cfg := by
  simp [stepConfig, h]

theorem runDTM_halted (M : DTM) :
    ∀ (k : Nat) (cfg : Config M),
      (cfg.state = M.accept ∨ cfg.state = M.reject) →
      runDTM M k cfg = cfg
  | 0, _, _ => rfl
  | k + 1, cfg, h => by
    simp only [runDTM, stepConfig_halted M cfg h]
    exact runDTM_halted M k cfg h

/-! ## Verifier DTM Construction -/

/-- Number of control states used by the prefix-free pair decoder. -/
def decStates : Nat := 23

/-- Embed a state of `M` into `Fin (decStates + M.numStates)`. -/
def liftState (M : DTM) (s : Fin M.numStates) : Fin (decStates + M.numStates) :=
  ⟨decStates + s.val, by omega⟩

theorem liftState_inj (M : DTM) {s1 s2 : Fin M.numStates}
    (h : liftState M s1 = liftState M s2) : s1 = s2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [liftState] at hv
  exact hv

/-- Transition function for the 23-state in-place decoder of `encodePair x w`. -/
def decStep (M : DTM) (i : Nat) (sym : TapeSymbol) :
    Fin (decStates + M.numStates) × TapeSymbol × Move :=
  match i, sym with
  -- 0: scan0 (first bit of a doubled pair or delimiter)
  | 0, TapeSymbol.bit false => (⟨1, by unfold decStates; omega⟩, TapeSymbol.bit false, Move.right)
  | 0, TapeSymbol.bit true  => (⟨2, by unfold decStates; omega⟩, TapeSymbol.bit true, Move.right)
  | 0, TapeSymbol.blank     => (liftState M M.reject, TapeSymbol.blank, Move.stay)
  -- 1: scan1F (second bit after false; true triggers delimiter [false, true])
  | 1, TapeSymbol.bit false => (⟨0, by unfold decStates; omega⟩, TapeSymbol.bit false, Move.right)
  | 1, TapeSymbol.bit true  => (⟨3, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 1, TapeSymbol.blank     => (liftState M M.reject, TapeSymbol.blank, Move.stay)
  -- 2: scan1T (second bit after true)
  | 2, TapeSymbol.bit true  => (⟨0, by unfold decStates; omega⟩, TapeSymbol.bit true, Move.right)
  | 2, s                    => (liftState M M.reject, s, Move.stay)
  -- 3: gotoEndW (walk right across certificate w until blank)
  | 3, TapeSymbol.bit b     => (⟨3, by unfold decStates; omega⟩, TapeSymbol.bit b, Move.right)
  | 3, TapeSymbol.blank     => (⟨4, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  -- 4: eraseWBack (erase w right-to-left until the blank placed at delimiter's true)
  | 4, TapeSymbol.bit _     => (⟨4, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  | 4, TapeSymbol.blank     => (⟨5, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  -- 5: eraseFalse (erase the false of [false, true] and step onto last bit of dbl(x))
  | 5, _                    => (⟨6, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  -- 6: initDecode (empty x jumps directly to M.start; non-empty keeps rightmost bit)
  | 6, TapeSymbol.blank     => (liftState M M.start, TapeSymbol.blank, Move.stay)
  | 6, TapeSymbol.bit b     => (⟨7, by unfold decStates; omega⟩, TapeSymbol.bit b, Move.left)
  -- 7: initEraseFirst (erase the first copy of the rightmost bit)
  | 7, _                    => (⟨8, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  -- 8: decodeCheck (if blank, x had length 1 -> seekStartRight; else erase pair and carry)
  | 8, TapeSymbol.blank     => (⟨22, by unfold decStates; omega⟩, TapeSymbol.blank, Move.stay)
  | 8, TapeSymbol.bit false => (⟨9, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  | 8, TapeSymbol.bit true  => (⟨10, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  -- 9/10: erasePairFirst (erase the other copy of the carried bit)
  | 9, _                    => (⟨11, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  | 10, _                   => (⟨12, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  -- 11/12: checkMore (check whether more pairs remain to the left)
  | 11, TapeSymbol.blank    => (⟨18, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 11, TapeSymbol.bit c    => (⟨13, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.right)
  | 12, TapeSymbol.blank    => (⟨19, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 12, TapeSymbol.bit c    => (⟨14, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.right)
  -- 13/14: carryCont (carry bit right across blanks to the decoded block, more pairs remain)
  | 13, TapeSymbol.blank    => (⟨13, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 13, TapeSymbol.bit c    => (⟨15, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.left)
  | 14, TapeSymbol.blank    => (⟨14, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 14, TapeSymbol.bit c    => (⟨16, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.left)
  -- 15/16: placeCont (write carried bit and head left to next pair)
  | 15, _                   => (⟨17, by unfold decStates; omega⟩, TapeSymbol.bit false, Move.left)
  | 16, _                   => (⟨17, by unfold decStates; omega⟩, TapeSymbol.bit true, Move.left)
  -- 17: seekLeft (walk left across blanks to the next pair)
  | 17, TapeSymbol.blank    => (⟨17, by unfold decStates; omega⟩, TapeSymbol.blank, Move.left)
  | 17, TapeSymbol.bit c    => (⟨8, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.stay)
  -- 18/19: carryFinal (carry the last bit right across blanks to the decoded block)
  | 18, TapeSymbol.blank    => (⟨18, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 18, TapeSymbol.bit c    => (⟨20, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.left)
  | 19, TapeSymbol.blank    => (⟨19, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 19, TapeSymbol.bit c    => (⟨21, by unfold decStates; omega⟩, TapeSymbol.bit c, Move.left)
  -- 20/21: placeFinal (write the leftmost bit and hand off to M.start)
  | 20, _                   => (liftState M M.start, TapeSymbol.bit false, Move.stay)
  | 21, _                   => (liftState M M.start, TapeSymbol.bit true, Move.stay)
  -- 22: seekStartRight (for 1-bit x, walk right across blanks to the single bit and start M)
  | 22, TapeSymbol.blank    => (⟨22, by unfold decStates; omega⟩, TapeSymbol.blank, Move.right)
  | 22, TapeSymbol.bit c    => (liftState M M.start, TapeSymbol.bit c, Move.stay)
  -- unreachable fallback
  | _, s                    => (liftState M M.reject, s, Move.stay)

/-- Verifier DTM that decodes `encodePair x w` to `x` and simulates `M`. -/
def verifierDTM (M : DTM) : DTM where
  numStates := decStates + M.numStates
  start := ⟨0, by unfold decStates; omega⟩
  accept := liftState M M.accept
  reject := liftState M M.reject
  accept_ne_reject := fun h => M.accept_ne_reject (liftState_inj M h)
  transition := fun s sym =>
    if _ : s.val < decStates then
      decStep M s.val sym
    else
      let ms : Fin M.numStates := ⟨s.val - decStates, by omega⟩
      let (ns, ws, dir) := M.transition ms sym
      (liftState M ns, ws, dir)

/-- Construct a decoder control state of `verifierDTM M`. -/
def decState (M : DTM) (i : Nat) (hi : i < decStates := by decide) :
    Fin (verifierDTM M).numStates :=
  ⟨i, by show i < decStates + M.numStates; omega⟩

/-- Embed a state of `M` as a state of `verifierDTM M`. -/
def embedState (M : DTM) (s : Fin M.numStates) : Fin (verifierDTM M).numStates :=
  liftState M s

theorem embedState_inj (M : DTM) {s1 s2 : Fin M.numStates}
    (h : embedState M s1 = embedState M s2) : s1 = s2 :=
  liftState_inj M h

theorem stepConfig_dec (M : DTM) (i : Nat) (hi : i < decStates) (t : Tape) :
    stepConfig (verifierDTM M) { state := decState M i hi, tape := t } =
      let (ns, ws, dir) := decStep M i t.head
      { state := ns, tape := moveTape t ws dir } := by
  have hnot :
      ¬ (decState M i hi = (verifierDTM M).accept ∨
         decState M i hi = (verifierDTM M).reject) := by
    rintro (h | h)
    · have hv := congrArg Fin.val h
      change i = decStates + M.accept.val at hv
      omega
    · have hv := congrArg Fin.val h
      change i = decStates + M.reject.val at hv
      omega
  unfold stepConfig
  simp only [hnot, ↓reduceIte]
  dsimp only [verifierDTM, decState]
  simp only [hi, ↓reduceDIte]

theorem stepConfig_embed (M : DTM) (s : Fin M.numStates) (t : Tape)
    (h : ¬ (s = M.accept ∨ s = M.reject)) :
    stepConfig (verifierDTM M) { state := embedState M s, tape := t } =
      let (ns, ws, dir) := M.transition s t.head
      { state := embedState M ns, tape := moveTape t ws dir } := by
  have hnot :
      ¬ (embedState M s = (verifierDTM M).accept ∨
         embedState M s = (verifierDTM M).reject) := by
    rintro (heq | heq)
    · exact h (Or.inl (embedState_inj M heq))
    · exact h (Or.inr (embedState_inj M heq))
  unfold stepConfig
  simp only [hnot, ↓reduceIte]
  dsimp only [verifierDTM, embedState, liftState]
  have hge : ¬ (decStates + s.val < decStates) := by omega
  have hsub : (⟨decStates + s.val - decStates, by omega⟩ : Fin M.numStates) = s := by
    apply Fin.ext
    simp
  simp only [hge, ↓reduceDIte, hsub]

/-! ## Simulation of `M` Inside `verifierDTM M` -/

theorem runDTM_verifier_sim (M : DTM) :
    ∀ (k : Nat) (s : Fin M.numStates) (t1 t2 : Tape),
      TapeEquiv t1 t2 →
      (runDTM (verifierDTM M) k { state := embedState M s, tape := t1 }).state =
        embedState M (runDTM M k { state := s, tape := t2 }).state ∧
      TapeEquiv
        (runDTM (verifierDTM M) k { state := embedState M s, tape := t1 }).tape
        (runDTM M k { state := s, tape := t2 }).tape
  | 0, _, _, _, hEq => ⟨rfl, hEq⟩
  | k + 1, s, t1, t2, hEq => by
    by_cases hHalt : s = M.accept ∨ s = M.reject
    · have hHaltV :
          embedState M s = (verifierDTM M).accept ∨
          embedState M s = (verifierDTM M).reject := by
        rcases hHalt with rfl | rfl
        · left; rfl
        · right; rfl
      rw [runDTM, runDTM]
      rw [stepConfig_halted M { state := s, tape := t2 } hHalt]
      rw [stepConfig_halted (verifierDTM M) { state := embedState M s, tape := t1 } hHaltV]
      exact runDTM_verifier_sim M k s t1 t2 hEq
    · rw [runDTM, runDTM]
      rw [stepConfig_embed M s t1 hHalt]
      have hStepM :
          stepConfig M { state := s, tape := t2 } =
            let (ns, ws, dir) := M.transition s t2.head
            { state := ns, tape := moveTape t2 ws dir } := by
        unfold stepConfig
        simp only [hHalt, ↓reduceIte]
      rw [hStepM, hEq.1]
      exact runDTM_verifier_sim M k (M.transition s t2.head).1
        (moveTape t1 (M.transition s t2.head).2.1 (M.transition s t2.head).2.2)
        (moveTape t2 (M.transition s t2.head).2.1 (M.transition s t2.head).2.2)
        (moveTape_equiv t1 t2 _ _ hEq)

/-! ## Decoder Correctness & Step Bounds -/

/-- Bit-doubled symbol sequence of a bitstring. -/
def dblBits : List Bool → List TapeSymbol
  | [] => []
  | b :: bs => TapeSymbol.bit b :: TapeSymbol.bit b :: dblBits bs

theorem dblBits_eq_map_flatMap :
    ∀ x : Bitstring,
      (x.flatMap fun b => [b, b]).map TapeSymbol.bit = dblBits x
  | [] => rfl
  | b :: bs => by
    simp [dblBits, dblBits_eq_map_flatMap bs]

theorem dblBits_append :
    ∀ xs ys : List Bool, dblBits (xs ++ ys) = dblBits xs ++ dblBits ys
  | [], _ => rfl
  | b :: bs, ys => by
    simp [dblBits, dblBits_append bs ys]

theorem dblBits_reverse :
    ∀ x : List Bool, (dblBits x).reverse = dblBits x.reverse
  | [] => rfl
  | b :: bs => by
    simp [dblBits, dblBits_reverse bs, dblBits_append]

theorem encodePair_length (x w : Bitstring) :
    (encodePair x w).length = 2 * x.length + 2 + w.length := by
  have hflat : (x.flatMap fun b => [b, b]).length = 2 * x.length := by
    induction x with
    | nil => simp
    | cons _ bs ih => simp [ih]; omega
  simp [encodePair, hflat]
  omega

/-- Tape layout when entering `gotoEndW` (state `3`) over remaining bits `w`. -/
private def gotoEndWTape (revL : List TapeSymbol) : List Bool → Tape
  | [] => { left := revL, head := TapeSymbol.blank, right := [] }
  | c :: cs => { left := revL, head := TapeSymbol.bit c, right := cs.map TapeSymbol.bit }

/-- Tape layout when entering `eraseWBack` (state `4`) with reversed bits `u` left to erase. -/
private def eraseWBackTape (L0 : List TapeSymbol) (k : Nat) : List Bool → Tape
  | [] => { left := L0, head := TapeSymbol.blank, right := List.replicate k TapeSymbol.blank }
  | c :: cs =>
    { left := cs.map TapeSymbol.bit ++ TapeSymbol.blank :: L0
      head := TapeSymbol.bit c
      right := List.replicate k TapeSymbol.blank }

/-- Tape layout when entering `phase2_loop` (state `8`) with `revLeft` remaining doubled pairs. -/
private def phase2Tape (r0 : Bool) (rs : List Bool) (gap trail : Nat) : List Bool → Tape
  | [] =>
    { left := []
      head := TapeSymbol.blank
      right := List.replicate gap TapeSymbol.blank ++
        TapeSymbol.bit r0 :: rs.map TapeSymbol.bit ++
        List.replicate trail TapeSymbol.blank }
  | b :: rest =>
    { left := TapeSymbol.bit b :: dblBits rest
      head := TapeSymbol.bit b
      right := List.replicate gap TapeSymbol.blank ++
        TapeSymbol.bit r0 :: rs.map TapeSymbol.bit ++
        List.replicate trail TapeSymbol.blank }

/-- Phase 1a: scanning doubled bit pairs in state `0` (`scan0`). -/
theorem scan_pairs (M : DTM) :
    ∀ (x : List Bool) (revL : List TapeSymbol) (tail : List TapeSymbol),
      runDTM (verifierDTM M) (2 * x.length)
        { state := decState M 0
          tape :=
            match dblBits x with
            | [] => { left := revL, head := TapeSymbol.bit false, right := tail }
            | s :: ss => { left := revL, head := s, right := ss ++ TapeSymbol.bit false :: tail } } =
        { state := decState M 0
          tape := { left := (dblBits x).reverse ++ revL
                    head := TapeSymbol.bit false
                    right := tail } }
  | [], _, _ => by simp [dblBits, runDTM]
  | b :: bs, revL, tail => by
    have hstep : 2 * (b :: bs).length = 2 + 2 * bs.length := by simp; omega
    rw [hstep, runDTM_add]
    cases b
    · -- b = false
      have h2 :
          runDTM (verifierDTM M) 2
            { state := decState M 0
              tape := { left := revL
                        head := TapeSymbol.bit false
                        right := TapeSymbol.bit false :: (dblBits bs ++ TapeSymbol.bit false :: tail) } } =
          { state := decState M 0
            tape :=
              match dblBits bs with
              | [] => { left := TapeSymbol.bit false :: TapeSymbol.bit false :: revL
                        head := TapeSymbol.bit false
                        right := tail }
              | s :: ss => { left := TapeSymbol.bit false :: TapeSymbol.bit false :: revL
                             head := s
                             right := ss ++ TapeSymbol.bit false :: tail } } := by
        cases hbs : dblBits bs with
        | nil =>
          simp only [runDTM]
          rw [stepConfig_dec M 0 (by decide)]
          simp only [decStep, moveTape]
          change stepConfig (verifierDTM M) { state := decState M 1, tape := _ } = _
          rw [stepConfig_dec M 1 (by decide)]
          rfl
        | cons s ss =>
          simp only [runDTM]
          rw [stepConfig_dec M 0 (by decide)]
          simp only [decStep, moveTape]
          change stepConfig (verifierDTM M) { state := decState M 1, tape := _ } = _
          rw [stepConfig_dec M 1 (by decide)]
          rfl
      simpa [dblBits, List.reverse_cons, List.append_assoc, h2] using
        scan_pairs M bs (TapeSymbol.bit false :: TapeSymbol.bit false :: revL) tail
    · -- b = true
      have h2 :
          runDTM (verifierDTM M) 2
            { state := decState M 0
              tape := { left := revL
                        head := TapeSymbol.bit true
                        right := TapeSymbol.bit true :: (dblBits bs ++ TapeSymbol.bit false :: tail) } } =
          { state := decState M 0
            tape :=
              match dblBits bs with
              | [] => { left := TapeSymbol.bit true :: TapeSymbol.bit true :: revL
                        head := TapeSymbol.bit false
                        right := tail }
              | s :: ss => { left := TapeSymbol.bit true :: TapeSymbol.bit true :: revL
                             head := s
                             right := ss ++ TapeSymbol.bit false :: tail } } := by
        cases hbs : dblBits bs with
        | nil =>
          simp only [runDTM]
          rw [stepConfig_dec M 0 (by decide)]
          simp only [decStep, moveTape]
          change stepConfig (verifierDTM M) { state := decState M 2, tape := _ } = _
          rw [stepConfig_dec M 2 (by decide)]
          rfl
        | cons s ss =>
          simp only [runDTM]
          rw [stepConfig_dec M 0 (by decide)]
          simp only [decStep, moveTape]
          change stepConfig (verifierDTM M) { state := decState M 2, tape := _ } = _
          rw [stepConfig_dec M 2 (by decide)]
          rfl
      simpa [dblBits, List.reverse_cons, List.append_assoc, h2] using
        scan_pairs M bs (TapeSymbol.bit true :: TapeSymbol.bit true :: revL) tail

/-- Phase 1b: walking right across `w` in state `3` (`gotoEndW`). -/
theorem gotoEndW_run (M : DTM) :
    ∀ (w : List Bool) (revL : List TapeSymbol),
      runDTM (verifierDTM M) w.length
        { state := decState M 3
          tape := gotoEndWTape revL w } =
        { state := decState M 3
          tape := { left := (w.map TapeSymbol.bit).reverse ++ revL
                    head := TapeSymbol.blank
                    right := [] } }
  | [], _ => by simp [runDTM, gotoEndWTape]
  | c :: cs, revL => by
    have hstep : (c :: cs).length = 1 + cs.length := by simp; omega
    rw [hstep, runDTM_add]
    have h1 :
        runDTM (verifierDTM M) 1
          { state := decState M 3
            tape := gotoEndWTape revL (c :: cs) } =
        { state := decState M 3
          tape := gotoEndWTape (TapeSymbol.bit c :: revL) cs } := by
      cases cs with
      | nil =>
        simp only [runDTM, gotoEndWTape]
        rw [stepConfig_dec M 3 (by decide)]
        rfl
      | cons d ds =>
        simp only [runDTM, gotoEndWTape]
        rw [stepConfig_dec M 3 (by decide)]
        rfl
    rw [h1]
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using
      gotoEndW_run M cs (TapeSymbol.bit c :: revL)

/-- Phase 1c: erasing `u` right-to-left in state `4` (`eraseWBack`). -/
theorem eraseWBack_run (M : DTM) :
    ∀ (u : List Bool) (L0 : List TapeSymbol) (k : Nat),
      runDTM (verifierDTM M) (u.length + 1)
        { state := decState M 4
          tape := eraseWBackTape L0 k u } =
        { state := decState M 5
          tape :=
            match L0 with
            | [] => { left := [], head := TapeSymbol.blank, right := List.replicate (k + u.length + 1) TapeSymbol.blank }
            | l :: ls => { left := ls, head := l, right := List.replicate (k + u.length + 1) TapeSymbol.blank } }
  | [], L0, k => by
    cases L0 with
    | nil =>
      simp only [runDTM, eraseWBackTape]
      rw [stepConfig_dec M 4 (by decide)]
      simp only [decStep, moveTape, List.length_nil, Nat.add_zero, List.replicate_succ]
      rfl
    | cons l ls =>
      simp only [runDTM, eraseWBackTape]
      rw [stepConfig_dec M 4 (by decide)]
      simp only [decStep, moveTape, List.length_nil, Nat.add_zero, List.replicate_succ]
      rfl
  | c :: cs, L0, k => by
    have hstep : (c :: cs).length + 1 = 1 + (cs.length + 1) := by simp; omega
    rw [hstep, runDTM_add]
    have h1 :
        runDTM (verifierDTM M) 1
          { state := decState M 4
            tape := eraseWBackTape L0 k (c :: cs) } =
        { state := decState M 4
          tape := eraseWBackTape L0 (k + 1) cs } := by
      cases cs with
      | nil =>
        simp only [runDTM, eraseWBackTape]
        rw [stepConfig_dec M 4 (by decide)]
        simp only [decStep, moveTape, List.map_nil, List.nil_append, List.replicate_succ]
        rfl
      | cons d ds =>
        simp only [runDTM, eraseWBackTape]
        rw [stepConfig_dec M 4 (by decide)]
        simp only [decStep, moveTape, List.map_cons, List.cons_append, List.replicate_succ]
        rfl
    rw [h1]
    have hrec := eraseWBack_run M cs L0 (k + 1)
    have hlen : k + 1 + cs.length + 1 = k + (c :: cs).length + 1 := by simp; omega
    simpa [hlen] using hrec

/-- Complete Phase 1: from `initConfig (verifierDTM M) (encodePair x w)`,
in `2 * x.length + 2 * w.length + 5` steps we reach state `6` (`initDecode`)
with `dblBits x.reverse` on the left/head and only blanks to the right. -/
theorem phase1_erase (M : DTM) (x w : Bitstring) :
    runDTM (verifierDTM M) (2 * x.length + 2 * w.length + 5)
      (initConfig (verifierDTM M) (encodePair x w)) =
      { state := decState M 6
        tape :=
          match dblBits x.reverse with
          | [] => { left := [], head := TapeSymbol.blank, right := List.replicate (w.length + 3) TapeSymbol.blank }
          | s :: ss => { left := ss, head := s, right := List.replicate (w.length + 3) TapeSymbol.blank } } := by
  have hinit :
      initConfig (verifierDTM M) (encodePair x w) =
        { state := decState M 0
          tape :=
            match dblBits x with
            | [] => { left := [], head := TapeSymbol.bit false, right := TapeSymbol.bit true :: w.map TapeSymbol.bit }
            | s :: ss =>
              { left := []
                head := s
                right := ss ++ TapeSymbol.bit false :: TapeSymbol.bit true :: w.map TapeSymbol.bit } } := by
    unfold initConfig initTape encodePair
    cases x with
    | nil =>
      rfl
    | cons b bs =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_append,
        List.map_cons, List.map_nil]
      rw [dblBits_eq_map_flatMap bs]
      simp [dblBits, List.append_assoc, decState, verifierDTM]
  rw [hinit]
  have hsplit :
      2 * x.length + 2 * w.length + 5 =
        2 * x.length + (2 + (w.length + (1 + ((w.reverse.length + 1) + 1)))) := by
    simp; omega
  rw [hsplit]
  rw [runDTM_add, scan_pairs M x [] (TapeSymbol.bit true :: w.map TapeSymbol.bit)]
  rw [List.append_nil, dblBits_reverse]
  -- 2 steps: scan0 on false -> scan1F on true -> gotoEndW on w
  rw [runDTM_add]
  have hdelim :
      runDTM (verifierDTM M) 2
        { state := decState M 0
          tape := { left := dblBits x.reverse
                    head := TapeSymbol.bit false
                    right := TapeSymbol.bit true :: w.map TapeSymbol.bit } } =
      { state := decState M 3
        tape := gotoEndWTape (TapeSymbol.blank :: TapeSymbol.bit false :: dblBits x.reverse) w } := by
    cases w with
    | nil =>
      simp only [runDTM, gotoEndWTape]
      rw [stepConfig_dec M 0 (by decide)]
      simp only [decStep, moveTape]
      change stepConfig (verifierDTM M) { state := decState M 1, tape := _ } = _
      rw [stepConfig_dec M 1 (by decide)]
      rfl
    | cons c cs =>
      simp only [runDTM, gotoEndWTape]
      rw [stepConfig_dec M 0 (by decide)]
      simp only [decStep, moveTape]
      change stepConfig (verifierDTM M) { state := decState M 1, tape := _ } = _
      rw [stepConfig_dec M 1 (by decide)]
      rfl
  rw [hdelim]
  -- w.length steps: gotoEndW_run
  rw [runDTM_add, gotoEndW_run M w (TapeSymbol.blank :: TapeSymbol.bit false :: dblBits x.reverse)]
  -- 1 step: gotoEndW sees blank, moves left into eraseWBack
  rw [runDTM_add]
  have hturn :
      runDTM (verifierDTM M) 1
        { state := decState M 3
          tape := { left := (w.map TapeSymbol.bit).reverse ++ TapeSymbol.blank :: TapeSymbol.bit false :: dblBits x.reverse
                    head := TapeSymbol.blank
                    right := [] } } =
      { state := decState M 4
        tape := eraseWBackTape (TapeSymbol.bit false :: dblBits x.reverse) 1 w.reverse } := by
    rw [← List.map_reverse]
    cases w.reverse with
    | nil =>
      simp only [runDTM, eraseWBackTape]
      rw [stepConfig_dec M 3 (by decide)]
      rfl
    | cons c cs =>
      simp only [runDTM, eraseWBackTape]
      rw [stepConfig_dec M 3 (by decide)]
      rfl
  rw [hturn]
  -- w.reverse.length + 1 steps: eraseWBack_run
  rw [runDTM_add, eraseWBack_run M w.reverse (TapeSymbol.bit false :: dblBits x.reverse) 1]
  -- 1 step: eraseFalse
  cases dblBits x.reverse with
  | nil =>
    have hlen : 1 + w.reverse.length + 1 + 1 = w.length + 3 := by simp; omega
    simp only [runDTM]
    rw [stepConfig_dec M 5 (by decide)]
    simp only [decStep, moveTape, ← List.replicate_succ, hlen]
    rfl
  | cons s ss =>
    have hlen : 1 + w.reverse.length + 1 + 1 = w.length + 3 := by simp; omega
    simp only [runDTM]
    rw [stepConfig_dec M 5 (by decide)]
    simp only [decStep, moveTape, ← List.replicate_succ, hlen]
    rfl

/-! ## Blank-Crossing Helper Lemmas for Phase 2 -/

private theorem replicate_append_single (n : Nat) (x : TapeSymbol) (xs : List TapeSymbol) :
    List.replicate n x ++ x :: xs = x :: (List.replicate n x ++ xs) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Walking right across `k` blanks in a blank-skipping state (`13`, `14`, `18`, `19`, or `22`). -/
theorem walk_blanks_right (M : DTM) (st : Nat) (hst : st < decStates)
    (hblank : decStep M st TapeSymbol.blank = (decState M st hst, TapeSymbol.blank, Move.right)) :
    ∀ (k : Nat) (revL : List TapeSymbol) (target : TapeSymbol) (rest : List TapeSymbol),
      runDTM (verifierDTM M) (k + 1)
        { state := decState M st hst
          tape := { left := revL
                    head := TapeSymbol.blank
                    right := List.replicate k TapeSymbol.blank ++ target :: rest } } =
        { state := decState M st hst
          tape := { left := List.replicate (k + 1) TapeSymbol.blank ++ revL
                    head := target
                    right := rest } }
  | 0, revL, target, rest => by
    simp only [runDTM]
    rw [stepConfig_dec M st hst]
    simp only [hblank, moveTape, List.replicate_succ, List.replicate_zero, List.nil_append,
      List.cons_append]
  | k + 1, revL, target, rest => by
    have hstep : k + 1 + 1 = 1 + (k + 1) := by omega
    rw [show runDTM (verifierDTM M) (k + 1 + 1)
        { state := decState M st hst
          tape := { left := revL
                    head := TapeSymbol.blank
                    right := List.replicate (k + 1) TapeSymbol.blank ++ target :: rest } } =
        runDTM (verifierDTM M) (1 + (k + 1))
        { state := decState M st hst
          tape := { left := revL
                    head := TapeSymbol.blank
                    right := List.replicate (k + 1) TapeSymbol.blank ++ target :: rest } } by
      rw [hstep]]
    rw [runDTM_add]
    have h1 :
        runDTM (verifierDTM M) 1
          { state := decState M st hst
            tape := { left := revL
                      head := TapeSymbol.blank
                      right := TapeSymbol.blank :: (List.replicate k TapeSymbol.blank ++ target :: rest) } } =
        { state := decState M st hst
          tape := { left := TapeSymbol.blank :: revL
                    head := TapeSymbol.blank
                    right := List.replicate k TapeSymbol.blank ++ target :: rest } } := by
      simp only [runDTM]
      rw [stepConfig_dec M st hst]
      simp only [hblank, moveTape]
    simp only [List.replicate_succ, List.cons_append]
    rw [h1, walk_blanks_right M st hst hblank k (TapeSymbol.blank :: revL) target rest]
    rw [replicate_append_single]
    simp only [List.replicate_succ, List.cons_append]

/-- Walking left across `k` blanks in state `17` (`seekLeft`). -/
theorem walk_blanks_left (M : DTM) :
    ∀ (k : Nat) (target : TapeSymbol) (Lrest : List TapeSymbol) (rightTail : List TapeSymbol),
      runDTM (verifierDTM M) (k + 1)
        { state := decState M 17
          tape := { left := List.replicate k TapeSymbol.blank ++ target :: Lrest
                    head := TapeSymbol.blank
                    right := rightTail } } =
        { state := decState M 17
          tape := { left := Lrest
                    head := target
                    right := List.replicate (k + 1) TapeSymbol.blank ++ rightTail } }
  | 0, target, Lrest, rightTail => by
    simp only [runDTM]
    rw [stepConfig_dec M 17 (by decide)]
    rfl
  | k + 1, target, Lrest, rightTail => by
    have hstep : k + 1 + 1 = 1 + (k + 1) := by omega
    rw [show runDTM (verifierDTM M) (k + 1 + 1)
        { state := decState M 17
          tape := { left := List.replicate (k + 1) TapeSymbol.blank ++ target :: Lrest
                    head := TapeSymbol.blank
                    right := rightTail } } =
        runDTM (verifierDTM M) (1 + (k + 1))
        { state := decState M 17
          tape := { left := List.replicate (k + 1) TapeSymbol.blank ++ target :: Lrest
                    head := TapeSymbol.blank
                    right := rightTail } } by
      rw [hstep]]
    rw [runDTM_add]
    have h1 :
        runDTM (verifierDTM M) 1
          { state := decState M 17
            tape := { left := TapeSymbol.blank :: (List.replicate k TapeSymbol.blank ++ target :: Lrest)
                      head := TapeSymbol.blank
                      right := rightTail } } =
        { state := decState M 17
          tape := { left := List.replicate k TapeSymbol.blank ++ target :: Lrest
                    head := TapeSymbol.blank
                    right := TapeSymbol.blank :: rightTail } } := by
      simp only [runDTM]
      rw [stepConfig_dec M 17 (by decide)]
      rfl
    simp only [List.replicate_succ, List.cons_append]
    rw [h1, walk_blanks_left M k target Lrest (TapeSymbol.blank :: rightTail)]
    rw [replicate_append_single]
    simp only [List.replicate_succ, List.cons_append]

/-! ## Phase 2: In-Place Compression Loop -/

/-- Phase 2 invariant: starting in state `8` (`decodeCheck`) with `revLeft`
doubled on the left/head, `gap ≥ 1` blanks in the middle, and non-empty
`r0 :: rs` already decoded on the right (plus `trail` trailing blanks),
`verifierDTM M` reaches `embedState M M.start` in at most
`revLeft.length * (2 * (gap + revLeft.length) + 10) + gap + 6` steps,
with a tape `TapeEquiv` to `initTape (revLeft.reverse ++ r0 :: rs)`. -/
theorem phase2_loop (M : DTM) :
    ∀ (revLeft : List Bool) (r0 : Bool) (rs : List Bool) (gap trail : Nat),
      ∃ t : Nat,
        t ≤ revLeft.length * (2 * (gap + revLeft.length) + 10) + gap + 6 ∧
        (runDTM (verifierDTM M) t
          { state := decState M 8
            tape := phase2Tape r0 rs gap trail revLeft }).state = embedState M M.start ∧
        TapeEquiv
          (runDTM (verifierDTM M) t
            { state := decState M 8
              tape := phase2Tape r0 rs gap trail revLeft }).tape
          (initTape (revLeft.reverse ++ r0 :: rs))
  | [], r0, rs, gap, trail => by
    refine ⟨1 + (gap + 1) + 1, by simp; omega, ?_⟩
    rw [runDTM_add, runDTM_add]
    have h1 :
        runDTM (verifierDTM M) 1
          { state := decState M 8
            tape := phase2Tape r0 rs gap trail [] } =
        { state := decState M 22
          tape := { left := []
                    head := TapeSymbol.blank
                    right := List.replicate gap TapeSymbol.blank ++
                      TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++
                      List.replicate trail TapeSymbol.blank) } } := by
      simp only [runDTM, phase2Tape]
      rw [stepConfig_dec M 8 (by decide)]
      simp only [decStep, moveTape, List.append_assoc, List.cons_append]
      rfl
    rw [h1]
    have hw := walk_blanks_right M 22 (by decide) rfl
      gap [] (TapeSymbol.bit r0) (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank)
    rw [hw, List.append_nil]
    have hfin :
        runDTM (verifierDTM M) 1
          { state := decState M 22
            tape := { left := List.replicate (gap + 1) TapeSymbol.blank
                      head := TapeSymbol.bit r0
                      right := rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank } } =
        { state := embedState M M.start
          tape := { left := List.replicate (gap + 1) TapeSymbol.blank
                    head := TapeSymbol.bit r0
                    right := rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank } } := by
      simp only [runDTM]
      rw [stepConfig_dec M 22 (by decide)]
      rfl
    rw [hfin]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i; exact symAt_blank_replicate (gap + 1) i
    · intro i; exact symAt_append_blanks (rs.map TapeSymbol.bit) trail i
  | [b], r0, rs, gap, trail => by
    refine ⟨3 + (gap + 2) + 2, by simp; omega, ?_⟩
    rw [runDTM_add, runDTM_add]
    cases b
    · -- b = false
      have h3 :
          runDTM (verifierDTM M) 3
            { state := decState M 8
              tape := phase2Tape r0 rs gap trail [false] } =
          { state := decState M 18
            tape := { left := [TapeSymbol.blank]
                      head := TapeSymbol.blank
                      right := List.replicate (gap + 1) TapeSymbol.blank ++
                        TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++
                        List.replicate trail TapeSymbol.blank) } } := by
        simp only [runDTM, phase2Tape, dblBits]
        rw [stepConfig_dec M 8 (by decide)]
        simp only [decStep, moveTape]
        change stepConfig (verifierDTM M) (stepConfig (verifierDTM M) { state := decState M 9, tape := _ }) = _
        rw [stepConfig_dec M 9 (by decide)]
        simp only [decStep, moveTape]
        change stepConfig (verifierDTM M) { state := decState M 11, tape := _ } = _
        rw [stepConfig_dec M 11 (by decide)]
        simp only [decStep, moveTape, List.replicate_succ, List.append_assoc, List.cons_append]
        rfl
      rw [h3]
      have hw := walk_blanks_right M 18 (by decide) rfl
        (gap + 1) [TapeSymbol.blank] (TapeSymbol.bit r0)
        (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank)
      rw [hw]
      have h2 :
          runDTM (verifierDTM M) 2
            { state := decState M 18
              tape := { left := List.replicate (gap + 2) TapeSymbol.blank ++ [TapeSymbol.blank]
                        head := TapeSymbol.bit r0
                        right := rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank } } =
          { state := embedState M M.start
            tape := { left := List.replicate (gap + 1) TapeSymbol.blank ++ [TapeSymbol.blank]
                      head := TapeSymbol.bit false
                      right := TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank) } } := by
        simp only [runDTM]
        rw [stepConfig_dec M 18 (by decide)]
        simp only [decStep, moveTape, List.replicate_succ, List.cons_append]
        change stepConfig (verifierDTM M) { state := decState M 20, tape := _ } = _
        rw [stepConfig_dec M 20 (by decide)]
        rfl
      rw [h2]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro i
        have hrep :
            List.replicate (gap + 1) TapeSymbol.blank ++ [TapeSymbol.blank] =
            List.replicate (gap + 2) TapeSymbol.blank := by
          rw [replicate_append_single]
          simp [List.replicate_succ]
        rw [hrep]
        exact symAt_blank_replicate (gap + 2) i
      · intro i
        simpa [initTape, List.cons_append] using
          symAt_append_blanks (TapeSymbol.bit r0 :: rs.map TapeSymbol.bit) trail i
    · -- b = true
      have h3 :
          runDTM (verifierDTM M) 3
            { state := decState M 8
              tape := phase2Tape r0 rs gap trail [true] } =
          { state := decState M 19
            tape := { left := [TapeSymbol.blank]
                      head := TapeSymbol.blank
                      right := List.replicate (gap + 1) TapeSymbol.blank ++
                        TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++
                        List.replicate trail TapeSymbol.blank) } } := by
        simp only [runDTM, phase2Tape, dblBits]
        rw [stepConfig_dec M 8 (by decide)]
        simp only [decStep, moveTape]
        change stepConfig (verifierDTM M) (stepConfig (verifierDTM M) { state := decState M 10, tape := _ }) = _
        rw [stepConfig_dec M 10 (by decide)]
        simp only [decStep, moveTape]
        change stepConfig (verifierDTM M) { state := decState M 12, tape := _ } = _
        rw [stepConfig_dec M 12 (by decide)]
        simp only [decStep, moveTape, List.replicate_succ, List.append_assoc, List.cons_append]
        rfl
      rw [h3]
      have hw := walk_blanks_right M 19 (by decide) rfl
        (gap + 1) [TapeSymbol.blank] (TapeSymbol.bit r0)
        (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank)
      rw [hw]
      have h2 :
          runDTM (verifierDTM M) 2
            { state := decState M 19
              tape := { left := List.replicate (gap + 2) TapeSymbol.blank ++ [TapeSymbol.blank]
                        head := TapeSymbol.bit r0
                        right := rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank } } =
          { state := embedState M M.start
            tape := { left := List.replicate (gap + 1) TapeSymbol.blank ++ [TapeSymbol.blank]
                      head := TapeSymbol.bit true
                      right := TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank) } } := by
        simp only [runDTM]
        rw [stepConfig_dec M 19 (by decide)]
        simp only [decStep, moveTape, List.replicate_succ, List.cons_append]
        change stepConfig (verifierDTM M) { state := decState M 21, tape := _ } = _
        rw [stepConfig_dec M 21 (by decide)]
        rfl
      rw [h2]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro i
        have hrep :
            List.replicate (gap + 1) TapeSymbol.blank ++ [TapeSymbol.blank] =
            List.replicate (gap + 2) TapeSymbol.blank := by
          rw [replicate_append_single]
          simp [List.replicate_succ]
        rw [hrep]
        exact symAt_blank_replicate (gap + 2) i
      · intro i
        simpa [initTape, List.cons_append] using
          symAt_append_blanks (TapeSymbol.bit r0 :: rs.map TapeSymbol.bit) trail i
  | b :: b' :: rest, r0, rs, gap, trail => by
    rcases phase2_loop M (b' :: rest) b (r0 :: rs) (gap + 1) trail with ⟨tRec, htRec, hStRec, hEqRec⟩
    refine ⟨(3 + (gap + 2) + 2 + (gap + 1) + 1) + tRec, ?_, ?_⟩
    · simp only [List.length_cons] at htRec ⊢
      have h1 : gap + 1 + (rest.length + 1) = gap + (rest.length + 1 + 1) := by omega
      rw [h1] at htRec
      have h2 :
          (rest.length + 1 + 1) * (2 * (gap + (rest.length + 1 + 1)) + 10) =
          (rest.length + 1) * (2 * (gap + (rest.length + 1 + 1)) + 10) +
            (2 * (gap + (rest.length + 1 + 1)) + 10) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [runDTM_add]
      have hcycle :
          runDTM (verifierDTM M) (3 + (gap + 2) + 2 + (gap + 1) + 1)
            { state := decState M 8
              tape := phase2Tape r0 rs gap trail (b :: b' :: rest) } =
          { state := decState M 8
            tape := phase2Tape b (r0 :: rs) (gap + 1) trail (b' :: rest) } := by
        rw [runDTM_add (verifierDTM M) (3 + (gap + 2) + 2 + (gap + 1)) 1]
        rw [runDTM_add (verifierDTM M) (3 + (gap + 2) + 2) (gap + 1)]
        rw [runDTM_add (verifierDTM M) (3 + (gap + 2)) 2]
        rw [runDTM_add (verifierDTM M) 3 (gap + 2)]
        cases b
        · -- b = false
          have h3 :
              runDTM (verifierDTM M) 3
                { state := decState M 8
                  tape := phase2Tape r0 rs gap trail (false :: b' :: rest) } =
              { state := decState M 13
                tape := { left := TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest
                          head := TapeSymbol.blank
                          right := List.replicate (gap + 1) TapeSymbol.blank ++
                            TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++
                            List.replicate trail TapeSymbol.blank) } } := by
            simp only [runDTM, phase2Tape, dblBits]
            rw [stepConfig_dec M 8 (by decide)]
            simp only [decStep, moveTape]
            change stepConfig (verifierDTM M) (stepConfig (verifierDTM M) { state := decState M 9, tape := _ }) = _
            rw [stepConfig_dec M 9 (by decide)]
            simp only [decStep, moveTape]
            change stepConfig (verifierDTM M) { state := decState M 11, tape := _ } = _
            rw [stepConfig_dec M 11 (by decide)]
            simp only [decStep, moveTape, List.replicate_succ, List.append_assoc, List.cons_append]
            rfl
          rw [h3]
          have hw := walk_blanks_right M 13 (by decide) rfl
            (gap + 1) (TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest)
            (TapeSymbol.bit r0) (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank)
          rw [hw]
          have h2 :
              runDTM (verifierDTM M) 2
                { state := decState M 13
                  tape := { left := List.replicate (gap + 2) TapeSymbol.blank ++
                              TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest
                            head := TapeSymbol.bit r0
                            right := rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank } } =
              { state := decState M 17
                tape := { left := List.replicate gap TapeSymbol.blank ++
                            TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest
                          head := TapeSymbol.blank
                          right := TapeSymbol.bit false :: TapeSymbol.bit r0 ::
                            (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank) } } := by
            simp only [runDTM]
            rw [stepConfig_dec M 13 (by decide)]
            simp only [decStep, moveTape, List.replicate_succ, List.cons_append]
            change stepConfig (verifierDTM M) { state := decState M 15, tape := _ } = _
            rw [stepConfig_dec M 15 (by decide)]
            rfl
          rw [h2]
          have hwl := walk_blanks_left M gap (TapeSymbol.bit b')
            (TapeSymbol.bit b' :: dblBits rest)
            (TapeSymbol.bit false :: TapeSymbol.bit r0 ::
              (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank))
          rw [hwl]
          simp only [runDTM, phase2Tape]
          rw [stepConfig_dec M 17 (by decide)]
          simp only [decStep, moveTape, List.map_cons, List.append_assoc, List.cons_append]
          rfl
        · -- b = true
          have h3 :
              runDTM (verifierDTM M) 3
                { state := decState M 8
                  tape := phase2Tape r0 rs gap trail (true :: b' :: rest) } =
              { state := decState M 14
                tape := { left := TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest
                          head := TapeSymbol.blank
                          right := List.replicate (gap + 1) TapeSymbol.blank ++
                            TapeSymbol.bit r0 :: (rs.map TapeSymbol.bit ++
                            List.replicate trail TapeSymbol.blank) } } := by
            simp only [runDTM, phase2Tape, dblBits]
            rw [stepConfig_dec M 8 (by decide)]
            simp only [decStep, moveTape]
            change stepConfig (verifierDTM M) (stepConfig (verifierDTM M) { state := decState M 10, tape := _ }) = _
            rw [stepConfig_dec M 10 (by decide)]
            simp only [decStep, moveTape]
            change stepConfig (verifierDTM M) { state := decState M 12, tape := _ } = _
            rw [stepConfig_dec M 12 (by decide)]
            simp only [decStep, moveTape, List.replicate_succ, List.append_assoc, List.cons_append]
            rfl
          rw [h3]
          have hw := walk_blanks_right M 14 (by decide) rfl
            (gap + 1) (TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest)
            (TapeSymbol.bit r0) (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank)
          rw [hw]
          have h2 :
              runDTM (verifierDTM M) 2
                { state := decState M 14
                  tape := { left := List.replicate (gap + 2) TapeSymbol.blank ++
                              TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest
                            head := TapeSymbol.bit r0
                            right := rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank } } =
              { state := decState M 17
                tape := { left := List.replicate gap TapeSymbol.blank ++
                            TapeSymbol.bit b' :: TapeSymbol.bit b' :: dblBits rest
                          head := TapeSymbol.blank
                          right := TapeSymbol.bit true :: TapeSymbol.bit r0 ::
                            (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank) } } := by
            simp only [runDTM]
            rw [stepConfig_dec M 14 (by decide)]
            simp only [decStep, moveTape, List.replicate_succ, List.cons_append]
            change stepConfig (verifierDTM M) { state := decState M 16, tape := _ } = _
            rw [stepConfig_dec M 16 (by decide)]
            rfl
          rw [h2]
          have hwl := walk_blanks_left M gap (TapeSymbol.bit b')
            (TapeSymbol.bit b' :: dblBits rest)
            (TapeSymbol.bit true :: TapeSymbol.bit r0 ::
              (rs.map TapeSymbol.bit ++ List.replicate trail TapeSymbol.blank))
          rw [hwl]
          simp only [runDTM, phase2Tape]
          rw [stepConfig_dec M 17 (by decide)]
          simp only [decStep, moveTape, List.map_cons, List.append_assoc, List.cons_append]
          rfl
      rw [hcycle]
      have hrev : (b' :: rest).reverse ++ b :: r0 :: rs = (b :: b' :: rest).reverse ++ r0 :: rs := by
        simp [List.reverse_cons, List.append_assoc]
      rw [← hrev]
      exact ⟨hStRec, hEqRec⟩

/-- Full decoder specification: on any `encodePair x w`, `verifierDTM M` reaches
`embedState M M.start` with a tape `TapeEquiv` to `initTape x` within
`20 * ((encodePair x w).length ^ 2 + 1)` steps. -/
theorem decoder_reaches_start (M : DTM) (x w : Bitstring) :
    ∃ tDec : Nat,
      tDec ≤ 20 * ((encodePair x w).length ^ 2 + 1) ∧
      (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w))).state =
        embedState M M.start ∧
      TapeEquiv
        (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w))).tape
        (initTape x) := by
  have hN : (encodePair x w).length = 2 * x.length + 2 + w.length := encodePair_length x w
  cases hxr : x.reverse with
  | nil =>
    have hx : x = [] := List.reverse_eq_nil_iff.mp hxr
    subst hx
    refine ⟨2 * ([] : Bitstring).length + 2 * w.length + 5 + 1, ?_, ?_⟩
    · rw [hN]
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
      have hsq : w.length ≤ (2 + w.length) ^ 2 := by
        have hle : w.length ≤ 2 + w.length := by omega
        calc w.length ≤ 2 + w.length := hle
          _ = (2 + w.length) * 1 := by omega
          _ ≤ (2 + w.length) * (2 + w.length) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 + w.length) ^ 2 := by simp [Nat.pow_succ]
      omega
    · rw [runDTM_add, phase1_erase M [] w]
      simp only [List.reverse_nil, dblBits]
      have h1 :
          runDTM (verifierDTM M) 1
            { state := decState M 6
              tape := { left := []
                        head := TapeSymbol.blank
                        right := List.replicate (w.length + 3) TapeSymbol.blank } } =
          { state := embedState M M.start
            tape := { left := []
                      head := TapeSymbol.blank
                      right := List.replicate (w.length + 3) TapeSymbol.blank } } := by
        simp only [runDTM]
        rw [stepConfig_dec M 6 (by decide)]
        rfl
      rw [h1]
      refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
      intro i
      exact symAt_blank_replicate (w.length + 3) i
  | cons last revRest =>
    have hx : x = revRest.reverse ++ [last] := by
      have := congrArg List.reverse hxr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    rcases phase2_loop M revRest last [] 1 (w.length + 3) with ⟨t2, ht2, hSt2, hEq2⟩
    refine ⟨(2 * x.length + 2 * w.length + 5) + 2 + t2, ?_, ?_⟩
    · have hlen_rev : revRest.length + 1 = x.length := by
        have := congrArg List.length hxr
        simpa using this.symm
      rw [hN]
      have hNsq : (2 * x.length + 2 + w.length) * (2 * x.length + 2 + w.length) =
          (2 * x.length + 2 + w.length) ^ 2 := by
        simp [Nat.pow_succ]
      have hrev_le : revRest.length ≤ 2 * x.length + 2 + w.length := by omega
      have hterm1 : revRest.length * (2 * (1 + revRest.length) + 10) ≤
          2 * (2 * x.length + 2 + w.length) ^ 2 + 12 * (2 * x.length + 2 + w.length) := by
        have hm :
            revRest.length * (2 * (1 + revRest.length) + 10) =
            2 * (revRest.length * revRest.length) + 12 * revRest.length := by
          have : 2 * (1 + revRest.length) + 10 = 2 * revRest.length + 12 := by omega
          rw [this, Nat.mul_add]
          have hmul : revRest.length * (2 * revRest.length) = 2 * (revRest.length * revRest.length) := by
            rw [← Nat.mul_assoc, Nat.mul_comm revRest.length 2, Nat.mul_assoc]
          have hmul2 : revRest.length * 12 = 12 * revRest.length := Nat.mul_comm _ _
          omega
        have hsq_le : revRest.length * revRest.length ≤ (2 * x.length + 2 + w.length) ^ 2 := by
          rw [← hNsq]
          exact Nat.mul_le_mul hrev_le hrev_le
        omega
      have hlin : 2 * x.length + 2 + w.length ≤ (2 * x.length + 2 + w.length) ^ 2 := by
        rw [← hNsq]
        have := Nat.mul_le_mul_left (2 * x.length + 2 + w.length) (show 1 ≤ 2 * x.length + 2 + w.length by omega)
        simpa [Nat.mul_one] using this
      omega
    · rw [runDTM_add, runDTM_add, phase1_erase M x w, hxr]
      simp only [dblBits]
      have h2 :
          runDTM (verifierDTM M) 2
            { state := decState M 6
              tape := { left := TapeSymbol.bit last :: dblBits revRest
                        head := TapeSymbol.bit last
                        right := List.replicate (w.length + 3) TapeSymbol.blank } } =
          { state := decState M 8
            tape := phase2Tape last [] 1 (w.length + 3) revRest } := by
        cases revRest with
        | nil =>
          simp only [runDTM, phase2Tape]
          rw [stepConfig_dec M 6 (by decide)]
          simp only [decStep, moveTape, dblBits]
          change stepConfig (verifierDTM M) { state := decState M 7, tape := _ } = _
          rw [stepConfig_dec M 7 (by decide)]
          rfl
        | cons b rest =>
          simp only [runDTM, phase2Tape]
          rw [stepConfig_dec M 6 (by decide)]
          simp only [decStep, moveTape, dblBits]
          change stepConfig (verifierDTM M) { state := decState M 7, tape := _ } = _
          rw [stepConfig_dec M 7 (by decide)]
          rfl
      rw [h2, hx]
      exact ⟨hSt2, hEq2⟩

/-! ## Main Theorem: P ⊆ NP -/

/-- Every language in **P** belongs to **NP**. -/
theorem p_subset_np {L : DecisionLanguage} (hL : InP L) : InNP L := by
  rcases hL with ⟨M, T, ⟨c, d, hPolyT⟩, hDec⟩
  let T' : Nat → Nat := fun N => 20 * (N ^ 2 + 1) + c * (N ^ d + 1)
  have hPolyDec : PolyBound (fun N => 20 * (N ^ 2 + 1)) :=
    ⟨20, 2, fun _ => Nat.le_refl _⟩
  have hPolySim : PolyBound (fun N => c * (N ^ d + 1)) :=
    ⟨c, d, fun _ => Nat.le_refl _⟩
  have hPolyT' : PolyBound T' := polyBound_add hPolyDec hPolySim
  have hRunEquiv :
      ∀ (x w : Bitstring),
        (runDTM (verifierDTM M) (T' (encodePair x w).length)
          (initConfig (verifierDTM M) (encodePair x w))).state =
          embedState M (runDTM M (T x.length) (initConfig M x)).state := by
    intro x w
    rcases decoder_reaches_start M x w with ⟨tDec, htDec, hStDec, hEqDec⟩
    have hM := (hDec x).1
    have hNlen : x.length ≤ (encodePair x w).length := by
      rw [encodePair_length]
      omega
    have hTle : T x.length ≤ c * ((encodePair x w).length ^ d + 1) := by
      have h1 := hPolyT x.length
      have hpow : x.length ^ d ≤ (encodePair x w).length ^ d :=
        Nat.pow_le_pow_left hNlen d
      have hmul : c * (x.length ^ d + 1) ≤ c * ((encodePair x w).length ^ d + 1) :=
        Nat.mul_le_mul_left c (Nat.add_le_add_right hpow 1)
      omega
    have htot : tDec + T x.length ≤ T' (encodePair x w).length := by
      dsimp only [T']
      omega
    have hsplit :
        T' (encodePair x w).length = tDec + (T x.length + (T' (encodePair x w).length - (tDec + T x.length))) := by
      omega
    have hHaltedM :
        (runDTM M (T x.length) (initConfig M x)).state = M.accept ∨
        (runDTM M (T x.length) (initConfig M x)).state = M.reject := by
      unfold haltsIn at hM
      simpa [Bool.or_eq_true, beq_iff_eq] using hM
    have hRunSim := runDTM_verifier_sim M (T x.length) M.start
      (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w))).tape
      (initTape x) hEqDec
    have hCfgDec :
        runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w)) =
        { state := embedState M M.start
          tape := (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w))).tape } := by
      cases hc : runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w)) with
      | mk st tp =>
        simp only [hc] at hStDec
        simp [hStDec]
    have hSimState :
        (runDTM (verifierDTM M) (T x.length)
          (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w)))).state =
          embedState M (runDTM M (T x.length) (initConfig M x)).state := by
      rw [hCfgDec]
      exact hRunSim.1
    have hHaltedV :
        (runDTM (verifierDTM M) (T x.length)
          (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w)))).state =
          (verifierDTM M).accept ∨
        (runDTM (verifierDTM M) (T x.length)
          (runDTM (verifierDTM M) tDec (initConfig (verifierDTM M) (encodePair x w)))).state =
          (verifierDTM M).reject := by
      rw [hSimState]
      rcases hHaltedM with hA | hR
      · left; rw [hA]; rfl
      · right; rw [hR]; rfl
    rw [hsplit, runDTM_add, runDTM_add, runDTM_halted (verifierDTM M) _ _ hHaltedV]
    exact hSimState
  refine ⟨verifierDTM M, T', fun _ => 0, hPolyT', polyBound_const 0, ?_, ?_⟩
  · intro x w
    have hM := (hDec x).1
    have hHaltedM :
        (runDTM M (T x.length) (initConfig M x)).state = M.accept ∨
        (runDTM M (T x.length) (initConfig M x)).state = M.reject := by
      unfold haltsIn at hM
      simpa [Bool.or_eq_true, beq_iff_eq] using hM
    unfold haltsIn
    rw [hRunEquiv x w]
    rcases hHaltedM with hA | hR
    · rw [hA]
      have : (embedState M M.accept == (verifierDTM M).accept) = true := beq_iff_eq.mpr rfl
      simp [this]
    · rw [hR]
      have : (embedState M M.reject == (verifierDTM M).reject) = true := beq_iff_eq.mpr rfl
      simp [this]
  · intro x
    have hAccEquiv :
        ∀ w : Bitstring,
          acceptsIn (verifierDTM M) (T' (encodePair x w).length) (encodePair x w) = true ↔
          acceptsIn M (T x.length) x = true := by
      intro w
      unfold acceptsIn
      rw [hRunEquiv x w]
      constructor
      · intro h
        have hEq : embedState M (runDTM M (T x.length) (initConfig M x)).state = embedState M M.accept :=
          beq_iff_eq.mp h
        exact beq_iff_eq.mpr (embedState_inj M hEq)
      · intro h
        have hEq : (runDTM M (T x.length) (initConfig M x)).state = M.accept :=
          beq_iff_eq.mp h
        rw [hEq]
        exact beq_iff_eq.mpr rfl
    constructor
    · intro hLx
      refine ⟨[], by simp, ?_⟩
      exact (hAccEquiv []).mpr ((hDec x).2.mp hLx)
    · rintro ⟨w, _, hAcc⟩
      exact (hDec x).2.mpr ((hAccEquiv w).mp hAcc)

end Theory.Ground.PSubsetNP
