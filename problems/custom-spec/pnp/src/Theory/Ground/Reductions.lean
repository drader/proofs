import Core.Defs
import Statements
import Theory.Ground.Basic
import Theory.Ground.PSubsetNP

/-!
# Ground Theory — Polynomial-Bound Algebra & Karp Reductions (`≤_p`)

Establishes:
1. Closure of `PolyBound` under monotonicity, multiplication, powers, and composition.
2. Output-length bound for single-tape DTMs (`(f x).length ≤ x.length + T x.length + 1`).
3. Sequential composition of DTMs (`composeDTM F M`) with zero tape-encoding overhead.
4. Polynomial-time computability (`PolyComputable`) and Karp reductions (`PolyReduces`).
5. Preorder laws (`polyReduces_refl`, `polyReduces_trans`), downward closure of `P`
   (`polyReduces_closed_inP`), `NPComplete`, and the Fundamental Theorem of
   NP-Completeness (`npComplete_inP_implies_PEqualsNP`).
-/

namespace Theory.Ground.Reductions

open Core.Defs
open Theory.Ground.Basic
open Theory.Ground.PSubsetNP

/-! ## Polynomial-Bound Closure Algebra -/

theorem polyBound_mono {f g : Nat → Nat} (hle : ∀ n, f n ≤ g n) (hg : PolyBound g) :
    PolyBound f := by
  rcases hg with ⟨c, d, h⟩
  exact ⟨c, d, fun n => Nat.le_trans (hle n) (h n)⟩

theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  rcases hf with ⟨c1, d1, h1⟩
  rcases hg with ⟨c2, d2, h2⟩
  refine ⟨4 * (c1 * c2), d1 + d2, ?_⟩
  intro n
  dsimp only
  have hfg : f n * g n ≤ (c1 * (n ^ d1 + 1)) * (c2 * (n ^ d2 + 1)) :=
    Nat.mul_le_mul (h1 n) (h2 n)
  have hrearr :
      (c1 * (n ^ d1 + 1)) * (c2 * (n ^ d2 + 1)) =
      (c1 * c2) * ((n ^ d1 + 1) * (n ^ d2 + 1)) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc (n ^ d1 + 1) c2, Nat.mul_comm (n ^ d1 + 1) c2,
      Nat.mul_assoc, ← Nat.mul_assoc]
  have hpoly : (n ^ d1 + 1) * (n ^ d2 + 1) ≤ 4 * (n ^ (d1 + d2) + 1) := by
    by_cases hn : n = 0
    · subst hn
      have hp1 : 0 ^ d1 ≤ 1 := by
        cases d1 with
        | zero => simp
        | succ _ => simp
      have hp2 : 0 ^ d2 ≤ 1 := by
        cases d2 with
        | zero => simp
        | succ _ => simp
      have hm : (0 ^ d1 + 1) * (0 ^ d2 + 1) ≤ 2 * 2 :=
        Nat.mul_le_mul (by omega) (by omega)
      have hge : 1 ≤ 0 ^ (d1 + d2) + 1 := Nat.le_add_left 1 _
      have h4 : 4 ≤ 4 * (0 ^ (d1 + d2) + 1) := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left 4 hge
      omega
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hle1 : n ^ d1 ≤ n ^ (d1 + d2) :=
        Nat.pow_le_pow_right hpos (Nat.le_add_right d1 d2)
      have hle2 : n ^ d2 ≤ n ^ (d1 + d2) :=
        Nat.pow_le_pow_right hpos (Nat.le_add_left d2 d1)
      have hexp :
          (n ^ d1 + 1) * (n ^ d2 + 1) = n ^ (d1 + d2) + n ^ d1 + n ^ d2 + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.pow_add]
        omega
      omega
  have hmul :
      (c1 * c2) * ((n ^ d1 + 1) * (n ^ d2 + 1)) ≤
      (c1 * c2) * (4 * (n ^ (d1 + d2) + 1)) :=
    Nat.mul_le_mul_left (c1 * c2) hpoly
  have hfin :
      (c1 * c2) * (4 * (n ^ (d1 + d2) + 1)) =
      4 * (c1 * c2) * (n ^ (d1 + d2) + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (c1 * c2) 4, Nat.mul_assoc]
  omega

theorem polyBound_pow {f : Nat → Nat} (hf : PolyBound f) :
    ∀ k : Nat, PolyBound (fun n => (f n) ^ k)
  | 0 => by
    simpa [Nat.pow_zero] using polyBound_const 1
  | k + 1 => by
    simpa [Nat.pow_succ] using polyBound_mul (polyBound_pow hf k) hf

theorem polyBound_comp {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  rcases hf with ⟨c, d, h⟩
  have hpow : PolyBound (fun n => (g n) ^ d) := polyBound_pow hg d
  have hsum : PolyBound (fun n => (g n) ^ d + 1) := polyBound_add hpow (polyBound_const 1)
  have hprod : PolyBound (fun n => c * ((g n) ^ d + 1)) := polyBound_mul (polyBound_const c) hsum
  exact polyBound_mono (fun n => h (g n)) hprod

/-! ## Tape Output-Length Bound -/

theorem moveTape_right_length (t : Tape) (sym : TapeSymbol) (m : Move) :
    (moveTape t sym m).right.length ≤ t.right.length + 1 := by
  cases m with
  | stay => simp [moveTape]
  | left =>
    cases hl : t.left <;> simp [moveTape, hl]
  | right =>
    cases hr : t.right <;> simp [moveTape, hr] <;> omega

theorem stepConfig_right_length (M : DTM) (cfg : Config M) :
    (stepConfig M cfg).tape.right.length ≤ cfg.tape.right.length + 1 := by
  unfold stepConfig
  split
  · omega
  · exact moveTape_right_length cfg.tape _ _

theorem runDTM_right_length (M : DTM) :
    ∀ (k : Nat) (cfg : Config M),
      (runDTM M k cfg).tape.right.length ≤ cfg.tape.right.length + k
  | 0, cfg => by simp [runDTM]
  | k + 1, cfg => by
    simp only [runDTM]
    have h1 := runDTM_right_length M k (stepConfig M cfg)
    have h2 := stepConfig_right_length M cfg
    omega

theorem symAt_of_ge :
    ∀ (xs : List TapeSymbol) (i : Nat), xs.length ≤ i → symAt xs i = TapeSymbol.blank
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, i + 1, h => symAt_of_ge xs i (by simp at h; omega)

theorem symAt_map_bit_lt :
    ∀ (bs : Bitstring) (i : Nat), i < bs.length →
      symAt (bs.map TapeSymbol.bit) i ≠ TapeSymbol.blank
  | [], _, h => by simp at h
  | b :: _, 0, _ => by simp [symAt]
  | _ :: bs, i + 1, h => symAt_map_bit_lt bs i (by simp at h; omega)

theorem length_le_of_tapeEquiv_initTape (t : Tape) (y : Bitstring)
    (hEq : TapeEquiv t (initTape y)) :
    y.length ≤ t.right.length + 1 := by
  cases y with
  | nil => simp
  | cons b bs =>
    simp only [List.length_cons]
    suffices h : bs.length ≤ t.right.length by omega
    by_cases hlt : t.right.length < bs.length
    · exfalso
      have h1 : symAt t.right t.right.length = TapeSymbol.blank :=
        symAt_of_ge t.right t.right.length (Nat.le_refl _)
      have h2 : symAt (bs.map TapeSymbol.bit) t.right.length ≠ TapeSymbol.blank :=
        symAt_map_bit_lt bs t.right.length hlt
      have h3 := hEq.2.2 t.right.length
      simp only [initTape] at h3
      rw [h1] at h3
      exact h2 h3.symm
    · omega

/-! ## Sequential DTM Composition -/

/-- Left-component state embedding into `composeDTM F M`. -/
def leftState (F M : DTM) (s : Fin F.numStates) : Fin (F.numStates + M.numStates) :=
  ⟨s.val, by omega⟩

/-- Right-component state embedding into `composeDTM F M`. -/
def rightState (F M : DTM) (s : Fin M.numStates) : Fin (F.numStates + M.numStates) :=
  ⟨F.numStates + s.val, by omega⟩

theorem leftState_inj (F M : DTM) {s1 s2 : Fin F.numStates}
    (h : leftState F M s1 = leftState F M s2) : s1 = s2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [leftState] at hv
  exact hv

theorem rightState_inj (F M : DTM) {s1 s2 : Fin M.numStates}
    (h : rightState F M s1 = rightState F M s2) : s1 = s2 := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [rightState] at hv
  exact hv

/-- Sequential composition of two DTMs: runs `F` until `F.accept`, then hands the
resulting tape directly to `M.start` (mapping `F.reject` to `M.reject`). -/
def composeDTM (F M : DTM) : DTM where
  numStates := F.numStates + M.numStates
  start := leftState F M F.start
  accept := rightState F M M.accept
  reject := rightState F M M.reject
  accept_ne_reject := fun h => M.accept_ne_reject (rightState_inj F M h)
  transition := fun s sym =>
    if h : s.val < F.numStates then
      let fs : Fin F.numStates := ⟨s.val, h⟩
      if fs = F.accept then
        (rightState F M M.start, sym, Move.stay)
      else if fs = F.reject then
        (rightState F M M.reject, sym, Move.stay)
      else
        let (ns, ws, dir) := F.transition fs sym
        (leftState F M ns, ws, dir)
    else
      let ms : Fin M.numStates := ⟨s.val - F.numStates, by omega⟩
      let (ns, ws, dir) := M.transition ms sym
      (rightState F M ns, ws, dir)

/-- Embed a state of `F` as a state of `composeDTM F M`. -/
def inL (F M : DTM) (s : Fin F.numStates) : Fin (composeDTM F M).numStates :=
  leftState F M s

/-- Embed a state of `M` as a state of `composeDTM F M`. -/
def inR (F M : DTM) (s : Fin M.numStates) : Fin (composeDTM F M).numStates :=
  rightState F M s

theorem inR_inj (F M : DTM) {s1 s2 : Fin M.numStates}
    (h : inR F M s1 = inR F M s2) : s1 = s2 :=
  rightState_inj F M h

theorem stepConfig_compose_left_running (F M : DTM) (s : Fin F.numStates) (t : Tape)
    (hnot : ¬ (s = F.accept ∨ s = F.reject)) :
    stepConfig (composeDTM F M) { state := inL F M s, tape := t } =
      { state := inL F M (stepConfig F { state := s, tape := t }).state
        tape := (stepConfig F { state := s, tape := t }).tape } := by
  have hnotC :
      ¬ (inL F M s = (composeDTM F M).accept ∨
         inL F M s = (composeDTM F M).reject) := by
    rintro (h | h)
    · have hv := congrArg Fin.val h
      change s.val = F.numStates + M.accept.val at hv
      omega
    · have hv := congrArg Fin.val h
      change s.val = F.numStates + M.reject.val at hv
      omega
  have hna : s ≠ F.accept := fun h => hnot (Or.inl h)
  have hnr : s ≠ F.reject := fun h => hnot (Or.inr h)
  unfold stepConfig
  simp only [hnotC, hnot, ↓reduceIte]
  dsimp only [composeDTM, inL, leftState]
  have hlt : s.val < F.numStates := s.isLt
  have hfin : (⟨s.val, hlt⟩ : Fin F.numStates) = s := Fin.eta s hlt
  simp only [hlt, ↓reduceDIte, hfin, hna, hnr, ↓reduceIte]

theorem stepConfig_compose_left_accept (F M : DTM) (t : Tape) :
    stepConfig (composeDTM F M) { state := inL F M F.accept, tape := t } =
      { state := inR F M M.start, tape := t } := by
  have hnotC :
      ¬ (inL F M F.accept = (composeDTM F M).accept ∨
         inL F M F.accept = (composeDTM F M).reject) := by
    rintro (h | h)
    · have hv := congrArg Fin.val h
      change F.accept.val = F.numStates + M.accept.val at hv
      omega
    · have hv := congrArg Fin.val h
      change F.accept.val = F.numStates + M.reject.val at hv
      omega
  unfold stepConfig
  simp only [hnotC, ↓reduceIte]
  dsimp only [composeDTM, inL, inR, leftState]
  have hlt : F.accept.val < F.numStates := F.accept.isLt
  have hfin : (⟨F.accept.val, hlt⟩ : Fin F.numStates) = F.accept := Fin.eta F.accept hlt
  simp only [hlt, ↓reduceDIte, hfin, ↓reduceIte, moveTape]

theorem stepConfig_compose_right (F M : DTM) (s : Fin M.numStates) (t : Tape)
    (h : ¬ (s = M.accept ∨ s = M.reject)) :
    stepConfig (composeDTM F M) { state := inR F M s, tape := t } =
      let (ns, ws, dir) := M.transition s t.head
      { state := inR F M ns, tape := moveTape t ws dir } := by
  have hnotC :
      ¬ (inR F M s = (composeDTM F M).accept ∨
         inR F M s = (composeDTM F M).reject) := by
    rintro (heq | heq)
    · exact h (Or.inl (inR_inj F M heq))
    · exact h (Or.inr (inR_inj F M heq))
  unfold stepConfig
  simp only [hnotC, ↓reduceIte]
  dsimp only [composeDTM, inR, rightState]
  have hge : ¬ (F.numStates + s.val < F.numStates) := by omega
  have hsub : (⟨F.numStates + s.val - F.numStates, by omega⟩ : Fin M.numStates) = s := by
    apply Fin.ext
    simp
  simp only [hge, ↓reduceDIte, hsub]

theorem runDTM_compose_right (F M : DTM) :
    ∀ (k : Nat) (s : Fin M.numStates) (t1 t2 : Tape),
      TapeEquiv t1 t2 →
      (runDTM (composeDTM F M) k { state := inR F M s, tape := t1 }).state =
        inR F M (runDTM M k { state := s, tape := t2 }).state ∧
      TapeEquiv
        (runDTM (composeDTM F M) k { state := inR F M s, tape := t1 }).tape
        (runDTM M k { state := s, tape := t2 }).tape
  | 0, _, _, _, hEq => ⟨rfl, hEq⟩
  | k + 1, s, t1, t2, hEq => by
    by_cases hHalt : s = M.accept ∨ s = M.reject
    · have hHaltC :
          inR F M s = (composeDTM F M).accept ∨
          inR F M s = (composeDTM F M).reject := by
        rcases hHalt with rfl | rfl
        · left; rfl
        · right; rfl
      rw [runDTM, runDTM]
      rw [stepConfig_halted M { state := s, tape := t2 } hHalt]
      rw [stepConfig_halted (composeDTM F M) { state := inR F M s, tape := t1 } hHaltC]
      exact runDTM_compose_right F M k s t1 t2 hEq
    · rw [runDTM, runDTM]
      rw [stepConfig_compose_right F M s t1 hHalt]
      have hStepM :
          stepConfig M { state := s, tape := t2 } =
            let (ns, ws, dir) := M.transition s t2.head
            { state := ns, tape := moveTape t2 ws dir } := by
        unfold stepConfig
        simp only [hHalt, ↓reduceIte]
      rw [hStepM, hEq.1]
      exact runDTM_compose_right F M k (M.transition s t2.head).1
        (moveTape t1 (M.transition s t2.head).2.1 (M.transition s t2.head).2.2)
        (moveTape t2 (M.transition s t2.head).2.1 (M.transition s t2.head).2.2)
        (moveTape_equiv t1 t2 _ _ hEq)

/-- If `F` reaches `F.accept` within `k` steps from `cfg`, then `composeDTM F M`
reaches `{ state := inR F M M.start, tape := (runDTM F k cfg).tape }` in at most
`k + 1` steps. -/
theorem compose_reaches_right (F M : DTM) :
    ∀ (k : Nat) (cfg : Config F),
      (runDTM F k cfg).state = F.accept →
      ∃ t0 : Nat,
        t0 ≤ k + 1 ∧
        runDTM (composeDTM F M) t0 { state := inL F M cfg.state, tape := cfg.tape } =
          { state := inR F M M.start, tape := (runDTM F k cfg).tape }
  | 0, cfg, hAcc => by
    simp only [runDTM] at hAcc ⊢
    refine ⟨1, by omega, ?_⟩
    simp only [runDTM, hAcc]
    exact stepConfig_compose_left_accept F M cfg.tape
  | k + 1, cfg, hAcc => by
    by_cases hNow : cfg.state = F.accept ∨ cfg.state = F.reject
    · rcases hNow with hA | hR
      · have hstay := runDTM_halted F (k + 1) cfg (Or.inl hA)
        refine ⟨1, by omega, ?_⟩
        rw [hstay]
        simp only [runDTM, hA]
        exact stepConfig_compose_left_accept F M cfg.tape
      · exfalso
        have hstay := runDTM_halted F (k + 1) cfg (Or.inr hR)
        rw [hstay] at hAcc
        exact F.accept_ne_reject (hAcc.symm.trans hR)
    · simp only [runDTM] at hAcc
      rcases compose_reaches_right F M k (stepConfig F cfg) hAcc with ⟨t0, ht0, hrun⟩
      refine ⟨t0 + 1, by omega, ?_⟩
      have hstep : t0 + 1 = 1 + t0 := by omega
      rw [hstep, runDTM_add]
      have h1 :
          runDTM (composeDTM F M) 1 { state := inL F M cfg.state, tape := cfg.tape } =
          { state := inL F M (stepConfig F cfg).state, tape := (stepConfig F cfg).tape } := by
        simp only [runDTM]
        exact stepConfig_compose_left_running F M cfg.state cfg.tape hNow
      rw [h1, hrun]
      rfl

/-! ## Polynomial-Time Computability & Karp Reductions -/

/-- `F` computes function `f : Bitstring → Bitstring` in time `T` if on every input `x`,
within `T x.length` steps it halts in `F.accept` with a tape observationally equivalent
to `initTape (f x)`. -/
def ComputesInTime (F : DTM) (T : Nat → Nat) (f : Bitstring → Bitstring) : Prop :=
  ∀ x : Bitstring,
    (runDTM F (T x.length) (initConfig F x)).state = F.accept ∧
    TapeEquiv (runDTM F (T x.length) (initConfig F x)).tape (initTape (f x))

/-- A function `f : Bitstring → Bitstring` is polynomial-time computable. -/
def PolyComputable (f : Bitstring → Bitstring) : Prop :=
  ∃ (F : DTM) (T : Nat → Nat), PolyBound T ∧ ComputesInTime F T f

/-- Polynomial-time many-one (Karp) reduction `L₁ ≤_p L₂`. -/
def PolyReduces (L₁ L₂ : DecisionLanguage) : Prop :=
  ∃ f : Bitstring → Bitstring,
    PolyComputable f ∧ ∀ x : Bitstring, L₁ x ↔ L₂ (f x)

theorem computesInTime_output_length {F : DTM} {T : Nat → Nat} {f : Bitstring → Bitstring}
    (hComp : ComputesInTime F T f) (x : Bitstring) :
    (f x).length ≤ x.length + T x.length + 1 := by
  have hlen := length_le_of_tapeEquiv_initTape
    (runDTM F (T x.length) (initConfig F x)).tape (f x) (hComp x).2
  have hright := runDTM_right_length F (T x.length) (initConfig F x)
  have hinit : (initConfig F x).tape.right.length ≤ x.length := by
    cases x <;> simp [initConfig, initTape]
  omega

/-- A 2-state DTM that immediately accepts in 0 steps, leaving the input tape untouched. -/
def idDTM : DTM := acceptAllDTM

theorem polyComputable_id : PolyComputable (fun x => x) := by
  refine ⟨idDTM, fun _ => 0, polyBound_const 0, ?_⟩
  intro x
  exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem polyReduces_refl (L : DecisionLanguage) : PolyReduces L L :=
  ⟨fun x => x, polyComputable_id, fun _ => Iff.rfl⟩

theorem polyComputable_comp {f g : Bitstring → Bitstring}
    (hf : PolyComputable f) (hg : PolyComputable g) :
    PolyComputable (fun x => g (f x)) := by
  rcases hf with ⟨F, TF, hPolyF, hCompF⟩
  rcases hg with ⟨G, TG, ⟨cG, dG, hPolyG⟩, hCompG⟩
  let B : Nat → Nat := fun n => n + TF n + 1
  have hPolyB : PolyBound B :=
    polyBound_add (polyBound_add polyBound_id hPolyF) (polyBound_const 1)
  let TG' : Nat → Nat := fun m => cG * (m ^ dG + 1)
  have hPolyTG' : PolyBound TG' := ⟨cG, dG, fun _ => Nat.le_refl _⟩
  let Tcomp : Nat → Nat := fun n => TF n + 1 + TG' (B n)
  have hPolyComp : PolyBound Tcomp :=
    polyBound_add (polyBound_add hPolyF (polyBound_const 1)) (polyBound_comp hPolyTG' hPolyB)
  refine ⟨composeDTM F G, Tcomp, hPolyComp, ?_⟩
  intro x
  rcases compose_reaches_right F G (TF x.length) (initConfig F x) (hCompF x).1 with
    ⟨t0, ht0, hReach⟩
  have hfx_le : (f x).length ≤ B x.length := computesInTime_output_length hCompF x
  have hTG_le : TG (f x).length ≤ TG' (B x.length) := by
    have h1 := hPolyG (f x).length
    have hpow : (f x).length ^ dG ≤ (B x.length) ^ dG := Nat.pow_le_pow_left hfx_le dG
    have hmul : cG * ((f x).length ^ dG + 1) ≤ cG * ((B x.length) ^ dG + 1) :=
      Nat.mul_le_mul_left cG (Nat.add_le_add_right hpow 1)
    dsimp only [TG']
    omega
  have htot : t0 + TG (f x).length ≤ Tcomp x.length := by
    dsimp only [Tcomp]
    omega
  have hsplit :
      Tcomp x.length = t0 + (TG (f x).length + (Tcomp x.length - (t0 + TG (f x).length))) := by
    omega
  have hInitEq :
      initConfig (composeDTM F G) x =
      { state := inL F G (initConfig F x).state, tape := (initConfig F x).tape } := rfl
  have hSim := runDTM_compose_right F G (TG (f x).length) G.start
    (runDTM F (TF x.length) (initConfig F x)).tape (initTape (f x)) (hCompF x).2
  have hHaltedC :
      (runDTM (composeDTM F G) (TG (f x).length)
        (runDTM (composeDTM F G) t0 (initConfig (composeDTM F G) x))).state =
        (composeDTM F G).accept ∨
      (runDTM (composeDTM F G) (TG (f x).length)
        (runDTM (composeDTM F G) t0 (initConfig (composeDTM F G) x))).state =
        (composeDTM F G).reject := by
    rw [hInitEq, hReach]
    left
    rw [hSim.1]
    change inR F G (runDTM G (TG (f x).length) (initConfig G (f x))).state = (composeDTM F G).accept
    rw [(hCompG (f x)).1]
    rfl
  rw [hsplit, runDTM_add, runDTM_add, runDTM_halted (composeDTM F G) _ _ hHaltedC]
  rw [hInitEq, hReach]
  refine ⟨?_, ?_⟩
  · rw [hSim.1]
    change inR F G (runDTM G (TG (f x).length) (initConfig G (f x))).state = (composeDTM F G).accept
    rw [(hCompG (f x)).1]
    rfl
  · have hEq1 := hSim.2
    have hEq2 := (hCompG (f x)).2
    exact ⟨hEq1.1.trans hEq2.1,
      fun i => (hEq1.2.1 i).trans (hEq2.2.1 i),
      fun i => (hEq1.2.2 i).trans (hEq2.2.2 i)⟩

theorem polyReduces_trans {L₁ L₂ L₃ : DecisionLanguage}
    (h12 : PolyReduces L₁ L₂) (h23 : PolyReduces L₂ L₃) :
    PolyReduces L₁ L₃ := by
  rcases h12 with ⟨f, hf, hiff12⟩
  rcases h23 with ⟨g, hg, hiff23⟩
  exact ⟨fun x => g (f x), polyComputable_comp hf hg, fun x => (hiff12 x).trans (hiff23 (f x))⟩

/-- **P** is closed downward under polynomial-time Karp reductions. -/
theorem polyReduces_closed_inP {L₁ L₂ : DecisionLanguage}
    (hRed : PolyReduces L₁ L₂) (hP : InP L₂) : InP L₁ := by
  rcases hRed with ⟨f, ⟨F, TF, hPolyF, hCompF⟩, hIff⟩
  rcases hP with ⟨M, TM, ⟨cM, dM, hPolyM⟩, hDecM⟩
  let B : Nat → Nat := fun n => n + TF n + 1
  have hPolyB : PolyBound B :=
    polyBound_add (polyBound_add polyBound_id hPolyF) (polyBound_const 1)
  let TM' : Nat → Nat := fun m => cM * (m ^ dM + 1)
  have hPolyTM' : PolyBound TM' := ⟨cM, dM, fun _ => Nat.le_refl _⟩
  let Tcomb : Nat → Nat := fun n => TF n + 1 + TM' (B n)
  have hPolyComb : PolyBound Tcomb :=
    polyBound_add (polyBound_add hPolyF (polyBound_const 1)) (polyBound_comp hPolyTM' hPolyB)
  refine ⟨composeDTM F M, Tcomb, hPolyComb, ?_⟩
  intro x
  rcases compose_reaches_right F M (TF x.length) (initConfig F x) (hCompF x).1 with
    ⟨t0, ht0, hReach⟩
  have hfx_le : (f x).length ≤ B x.length := computesInTime_output_length hCompF x
  have hTM_le : TM (f x).length ≤ TM' (B x.length) := by
    have h1 := hPolyM (f x).length
    have hpow : (f x).length ^ dM ≤ (B x.length) ^ dM := Nat.pow_le_pow_left hfx_le dM
    have hmul : cM * ((f x).length ^ dM + 1) ≤ cM * ((B x.length) ^ dM + 1) :=
      Nat.mul_le_mul_left cM (Nat.add_le_add_right hpow 1)
    dsimp only [TM']
    omega
  have htot : t0 + TM (f x).length ≤ Tcomb x.length := by
    dsimp only [Tcomb]
    omega
  have hsplit :
      Tcomb x.length = t0 + (TM (f x).length + (Tcomb x.length - (t0 + TM (f x).length))) := by
    omega
  have hM := (hDecM (f x)).1
  have hHaltedM :
      (runDTM M (TM (f x).length) (initConfig M (f x))).state = M.accept ∨
      (runDTM M (TM (f x).length) (initConfig M (f x))).state = M.reject := by
    unfold haltsIn at hM
    simpa [Bool.or_eq_true, beq_iff_eq] using hM
  have hInitEq :
      initConfig (composeDTM F M) x =
      { state := inL F M (initConfig F x).state, tape := (initConfig F x).tape } := rfl
  have hSim := runDTM_compose_right F M (TM (f x).length) M.start
    (runDTM F (TF x.length) (initConfig F x)).tape (initTape (f x)) (hCompF x).2
  have hFinalState :
      (runDTM (composeDTM F M) (Tcomb x.length) (initConfig (composeDTM F M) x)).state =
        inR F M (runDTM M (TM (f x).length) (initConfig M (f x))).state := by
    have hHaltedC :
        (runDTM (composeDTM F M) (TM (f x).length)
          (runDTM (composeDTM F M) t0 (initConfig (composeDTM F M) x))).state =
          (composeDTM F M).accept ∨
        (runDTM (composeDTM F M) (TM (f x).length)
          (runDTM (composeDTM F M) t0 (initConfig (composeDTM F M) x))).state =
          (composeDTM F M).reject := by
      rw [hInitEq, hReach, hSim.1]
      rcases hHaltedM with hA | hR
      · left
        change inR F M (runDTM M (TM (f x).length) (initConfig M (f x))).state = (composeDTM F M).accept
        rw [hA]; rfl
      · right
        change inR F M (runDTM M (TM (f x).length) (initConfig M (f x))).state = (composeDTM F M).reject
        rw [hR]; rfl
    rw [hsplit, runDTM_add, runDTM_add, runDTM_halted (composeDTM F M) _ _ hHaltedC]
    rw [hInitEq, hReach]
    exact hSim.1
  constructor
  · unfold haltsIn
    rw [hFinalState]
    rcases hHaltedM with hA | hR
    · rw [hA]
      have : (inR F M M.accept == (composeDTM F M).accept) = true := beq_iff_eq.mpr rfl
      simp [this]
    · rw [hR]
      have : (inR F M M.reject == (composeDTM F M).reject) = true := beq_iff_eq.mpr rfl
      simp [this]
  · rw [hIff x, (hDecM (f x)).2]
    unfold acceptsIn
    rw [hFinalState]
    constructor
    · intro h
      have hEq : (runDTM M (TM (f x).length) (initConfig M (f x))).state = M.accept :=
        beq_iff_eq.mp h
      rw [hEq]
      exact beq_iff_eq.mpr rfl
    · intro h
      have hEq : inR F M (runDTM M (TM (f x).length) (initConfig M (f x))).state = inR F M M.accept :=
        beq_iff_eq.mp h
      exact beq_iff_eq.mpr (inR_inj F M hEq)

/-! ## NP-Completeness & Equivalence to `P = NP` -/

/-- A language `L` is **NP-complete** if `L ∈ NP` and every language in **NP**
reduces to `L` in polynomial time. -/
def NPComplete (L : DecisionLanguage) : Prop :=
  InNP L ∧ ∀ L' : DecisionLanguage, InNP L' → PolyReduces L' L

/-- Fundamental Theorem of NP-Completeness: if any NP-complete language belongs to **P**,
then **P = NP**. -/
theorem npComplete_inP_implies_PEqualsNP {L : DecisionLanguage}
    (hNPC : NPComplete L) (hP : InP L) : Statements.PEqualsNP := by
  intro L' hNP'
  exact polyReduces_closed_inP (hNPC.2 L' hNP') hP

/-- Contrapositive: if **P ≠ NP**, then no NP-complete language belongs to **P**. -/
theorem pNeqNP_implies_npComplete_not_inP (hSep : Statements.PNeqNP)
    {L : DecisionLanguage} (hNPC : NPComplete L) : ¬ InP L :=
  fun hP => hSep (npComplete_inP_implies_PEqualsNP hNPC hP)

end Theory.Ground.Reductions
