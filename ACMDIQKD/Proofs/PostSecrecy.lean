/-
# Stage S3: Quantum secrecy (`MDIRunBoth .mid ≈[ε_pa + 2·ε_pe] MDIRunBoth .ideal`)

Bridges `MDIRunBoth .mid` vs `MDIRunBoth .ideal` directly to the reusable single-shot sifted-BB84
secrecy engine in `ACQKD.SiftSecrecy` (`stepMM_measAB_block`, `half_traceNorm_sifted_emit_le`):

1. **`MDIDeferAll mode ⟶ MDIRunBoth mode.toRunMode`** (`0` error): defers all classical randomness
   `(θ, π, pa, au, θ', kIdeal)` from `init` to `B.Start`.
2. **`MDIDeferAll mode ⟶ MDISwitch mode`** (`0` error): deterministically erases
   `(x, θ, π, pa, au, θ', y, kIdeal)` into `(pubMsg, bobBases, pass, keyOut)`.
3. **`MDISwitch .mid ≈[epsPA + 2·epsPE] MDISwitch .ideal`**: applies
   `ACQuantum.QSys.dist_le_of_phase_switch` at `i₀ = B.Start` with `Switched s := s.measured = true`,
   `Triggered s := s.measured = false ∧ (s.isHonest = true ∨ s.announced.isSome = true)`.
   On every triggered block, the basis-independent CPTP preparation (`prepHonestQ` or `prepAdvQ`)
   preserves `PosSemidef` and `trace`, after which `ACQKD.SiftSecrecy.stepMM_measAB_block` and
   `ACQKD.SiftSecrecy.half_traceNorm_sifted_emit_le` close the secrecy bound directly.
-/
import ACMDIQKD.Proofs.PostRun
import ACQuantum.Switch
import ACQKD.SiftSecrecy
import ACQKD.PostEngine

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
  ACQKD ACQKD.SiftSecrecy ACQKD.PostEngine ACMDIQKD.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACMDIQKD.PostSecrecy

noncomputable section

variable (n m k ℓ t : ℕ)

/-- Secrecy modes (`mid` vs `ideal`). -/
inductive SwitchMode
  | mid
  | ideal
  deriving DecidableEq

def SwitchMode.toRunMode : SwitchMode → RunMode
  | .mid => .mid
  | .ideal => .ideal

/-! ## Step 1: Deferring all classical randomness to `B.Start` (`MDIDeferAll`) -/

def defaultRunState : RunState n m k ℓ t :=
  { x := zeroBits n, θ := zeroBits n, π := Classical.arbitrary (TestSet m k),
    pa := Classical.arbitrary (Seed m ℓ), au := Classical.arbitrary (Seed m t),
    θ' := zeroBits n, y := zeroBits n, kIdeal := zeroBits ℓ,
    aliceSent := false, sentB := false, takenA := false, takenB := false,
    passArmed := false, announced := none, measured := false,
    baDelivered := false, answered := false, abDelivered := false,
    judged := false, vbDelivered := false }

def deferAllInit :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n ⊗ Qubits n) (RunState n m k ℓ t) :=
  .map ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) <|
    .pure (defaultRunState n m k ℓ t)

def deferAllHandle (mode : SwitchMode) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).A j × RunState n m k ℓ t)
  | .inl (.inr .Start), _, s =>
      if !s.measured then
        if s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB) then
          .map (prepHonestQ n) <|
          .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
          .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
          .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
          .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
          .meas (Bits n) inferInstance (eprMeasAQ θ) fun x' =>
          .meas (Bits n) inferInstance (eprMeasBQ θ') fun y' =>
          .map (eprResetQ n) <|
            .pure ((),
              { s with
                x := x', θ, π, pa, au, θ', y := y', kIdeal,
                sentB := true, takenA := true, takenB := true,
                announced := some ba, measured := true })
        else
          match s.announced with
          | none => .pure ((), { s with sentB := true })
          | some (b, a) =>
              .map (prepAdvQ n s.takenA s.takenB b a) <|
              .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
              .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
              .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
              .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
              .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
              .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
              .meas (Bits n) inferInstance (eprMeasAQ θ) fun x' =>
              .meas (Bits n) inferInstance (eprMeasBQ θ') fun y' =>
              .map (eprResetQ n) <|
                .pure ((),
                  { s with
                    x := x', θ, π, pa, au, θ', y := y', kIdeal,
                    sentB := true, measured := true })
      else
        .pure ((), s)
  | j, q, s => runBothHandle mode.toRunMode n m k ℓ t j q s

abbrev MDIDeferAll (mode : SwitchMode) :
    HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := deferAllInit n m k ℓ t
  handle := deferAllHandle n m k ℓ t mode

/-- State map `MDIDeferAll mode ⟶ MDIRunBoth mode.toRunMode`: samples all classical randomness
while `!s.measured`, identity once `s.measured = true`. -/
def mapDeferAllH (s : RunState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  if s.measured then writeP s (Qubits n ⊗ Qubits n)
  else
    ACLang.sample (Bits n) fun θ =>
    ACLang.sample (TestSet m k) fun π =>
    ACLang.sample (Seed m ℓ) fun pa =>
    ACLang.sample (Seed m t) fun au =>
    ACLang.sample (Bits n) fun θ' =>
    ACLang.sample (Bits ℓ) fun kIdeal =>
      writeP { s with θ, π, pa, au, θ', kIdeal } (Qubits n ⊗ Qubits n)

private theorem deferAll_inv_init (mode : SwitchMode) :
    HProg.All (fun s => runInv s) (MDIDeferAll n m k ℓ t mode).init := by
  dsimp only [MDIDeferAll, deferAllInit, defaultRunState]
  hprog_simp [runInv]; simp

private theorem deferAll_inv_step (mode : SwitchMode)
    (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j) (s : RunState n m k ℓ t)
    (hs : runInv s) :
    HProg.All (fun r => runInv r.2) ((MDIDeferAll n m k ℓ t mode).handle j q s) := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  rcases j with (a | b) | (em | eab | eba | evb)
  · cases a <;> (dsimp only [MDIDeferAll, deferAllHandle, runBothHandle]; hprog_simp [runInv]; try split_ifs) <;> simp_all
  · cases b
    · dsimp only [MDIDeferAll, deferAllHandle]
      cases measured
      · by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
        · simp only [Bool.not_false, hHon, ↓reduceIte]; hprog_simp [runInv]; simp_all
        · simp only [Bool.not_false, hHon, Bool.false_eq_true, ↓reduceIte]
          cases announced <;> (hprog_simp [runInv]; simp_all)
      · hprog_simp [runInv]; simp_all
    · dsimp only [MDIDeferAll, deferAllHandle, runBothHandle]; hprog_simp [runInv]; split_ifs <;> simp_all
  · cases em <;> (dsimp only [MDIDeferAll, deferAllHandle, runBothHandle]; hprog_simp [runInv]; try split_ifs) <;> simp_all
  · cases eab <;> (dsimp only [MDIDeferAll, deferAllHandle, runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all
  · cases eba <;> (dsimp only [MDIDeferAll, deferAllHandle, runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all
  · cases evb <;> (dsimp only [MDIDeferAll, deferAllHandle, runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all

set_option maxHeartbeats 800000 in
def deferAllToBothHomOn (mode : SwitchMode) :
    AC.Resource.HomOn (MDIDeferAll n m k ℓ t mode).res (MDIRunBoth mode.toRunMode n m k ℓ t).res :=
  HSystem.hom_of_inv_both (MDIDeferAll n m k ℓ t mode) (MDIRunBoth mode.toRunMode n m k ℓ t)
    runInv (defaultRunState n m k ℓ t) (by simp [defaultRunState, runInv])
    (mapDeferAllH n m k ℓ t)
    (deferAll_inv_init n m k ℓ t mode)
    (by
      dsimp only [MDIDeferAll, MDIRunBoth, deferAllInit, runInit, defaultRunState, HSystem.initM]
      simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_pure, mapDeferAllH,
        Bool.false_eq_true, ↓reduceIte, comp_sample_hom])
    (fun j q s hs => ⟨deferAll_inv_step n m k ℓ t mode j q s hs, by
      letI := (PostI n m k ℓ t).canQ j
      letI := (PostI n m k ℓ t).canA j
      rcases hs with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases hms : s.measured
      · have hbaF : s.baDelivered = false := by cases h : s.baDelivered; rfl; cases hms.symm.trans (hbaM h)
        have hanF : s.answered = false := by cases h : s.answered; rfl; cases hbaF.symm.trans (hanAB h).2
        have habF : s.abDelivered = false := by cases h : s.abDelivered; rfl; cases hanF.symm.trans (habAn h)
        have hjdF : s.judged = false := by cases h : s.judged; rfl; cases hms.symm.trans (hjdMAb h).1
        have hvbF : s.vbDelivered = false := by cases h : s.vbDelivered; rfl; cases hjdF.symm.trans (hvbJ h)
        have hrhs :
            (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapDeferAllH n m k ℓ t s) ≫
              (MDIRunBoth mode.toRunMode n m k ℓ t).stepM j =
            ACLang.sample (Bits n) fun θ =>
            ACLang.sample (TestSet m k) fun π =>
            ACLang.sample (Seed m ℓ) fun pa =>
            ACLang.sample (Seed m t) fun au =>
            ACLang.sample (Bits n) fun θ' =>
            ACLang.sample (Bits ℓ) fun kIdeal =>
              ((MDIRunBoth mode.toRunMode n m k ℓ t).handle j q { s with θ, π, pa, au, θ', kIdeal }).eval
                (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)) := by
          unfold mapDeferAllH
          split_ifs with h
          · exact Bool.noConfusion (hms.symm.trans h)
          · simp only [tensorHom_sample_right, sample_comp_hom]
            refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
              congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
              congrArg (ACLang.sample (Seed m t)) (funext fun au =>
              congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
              congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
            exact (MDIRunBoth mode.toRunMode n m k ℓ t).step_written j q { s with θ, π, pa, au, θ', kIdeal }
        rw [hrhs]
        rcases j with (a | b) | (em | eab | eba | evb)
        · cases a
          · dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle]
            simp only [HProg.eval_pure]
            unfold mapDeferAllH
            split_ifs with h
            · exact Bool.noConfusion (hms.symm.trans h)
            · simp only [tensorHom_sample_right]
          · dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle]
            simp only [hbaF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            conv_lhs => unfold mapDeferAllH
            split_ifs with h
            · exact Bool.noConfusion (hms.symm.trans h)
            · simp only [tensorHom_sample_right, hbaF]
        · cases b
          · dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle]
            by_cases hHon : s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB)
            · simp only [hms, hHon, Bool.not_false, ↓reduceIte, HProg.eval_draw, HProg.eval_map,
                HProg.eval_meas, HProg.eval_pure, mapDeferAllH, comp_sample_hom]
              -- Move `ba` inside `(θ, π, pa, au, θ', kIdeal)` on RHS (or pull `ba` out on LHS)
              rw [ACQuantum.Route.sample_comm]
              refine congrArg (ACLang.sample (Bits n)) (funext fun θ => ?_)
              rw [ACQuantum.Route.sample_comm]
              refine congrArg (ACLang.sample (TestSet m k)) (funext fun π => ?_)
              rw [ACQuantum.Route.sample_comm]
              refine congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa => ?_)
              rw [ACQuantum.Route.sample_comm]
              refine congrArg (ACLang.sample (Seed m t)) (funext fun au => ?_)
              rw [ACQuantum.Route.sample_comm]
              refine congrArg (ACLang.sample (Bits n)) (funext fun θ' => ?_)
              rw [ACQuantum.Route.sample_comm]
            · simp only [hms, hHon, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              cases hann : s.announced with
              | none =>
                simp only [HProg.eval_pure, mapDeferAllH, hms, Bool.false_eq_true, ↓reduceIte,
                  tensorHom_sample_right]
              | some ba =>
                simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                  mapDeferAllH, ↓reduceIte, comp_sample_hom]
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hms, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapDeferAllH, tensorHom_sample_right]
        · cases em <;> dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle] <;>
            split_ifs <;>
            simp only [HProg.eval_map, HProg.eval_pure, mapDeferAllH, hms, Bool.false_eq_true,
              ↓reduceIte, tensorHom_sample_right, comp_sample_hom]
        · cases eab
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH, hms,
              tensorHom_sample_right]
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hanF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH, hms,
              tensorHom_sample_right]
        · cases eba
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hms, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH,
              tensorHom_sample_right]
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hms, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH,
              tensorHom_sample_right]
        · cases evb
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hjdF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH, hms,
              tensorHom_sample_right]
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hjdF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH, hms,
              tensorHom_sample_right]
      · simp only [mapDeferAllH, hms, ↓reduceIte]
        rw [(MDIRunBoth mode.toRunMode n m k ℓ t).step_written j q s]
        rcases j with (a | b) | (em | eab | eba | evb)
        · cases a
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]
          · dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle]
            split_ifs <;> simp only [HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]
        · cases b
          · simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
              hms, Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferAllH]
          · dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle]
            split_ifs <;> simp only [HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]
        · cases em <;> dsimp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle] <;>
            split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]
        · cases eab <;> simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
            HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]
        · cases eba <;> simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
            HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]
        · cases evb <;> simp only [MDIDeferAll, MDIRunBoth, deferAllHandle, runBothHandle,
            HProg.eval_pure, mapDeferAllH, hms, ↓reduceIte]⟩)

/-! ## Step 2: Erasing raw variables into `(pubMsg, bobBases, pass, keyOut)` (`MDISwitch`) -/

structure SwitchState (n m k ℓ t : ℕ) where
  pubMsg : AliceMsg n m k ℓ t
  bobBases : BobMsg n
  pass : Bool
  keyOut : Option (Bits ℓ)
  aliceSent : Bool
  sentB : Bool
  takenA : Bool
  takenB : Bool
  passArmed : Bool
  announced : Option (Bits n × Bits n)
  measured : Bool
  baDelivered : Bool
  answered : Bool
  abDelivered : Bool
  judged : Bool
  vbDelivered : Bool

def SwitchState.equivTuple : SwitchState n m k ℓ t ≃
    (((AliceMsg n m k ℓ t × BobMsg n) × (Bool × Option (Bits ℓ))) ×
     ((Bool × Bool) × (Bool × Bool))) ×
    (((Bool × Option (Bits n × Bits n)) × (Bool × Bool)) ×
     ((Bool × Bool) × (Bool × Bool))) where
  toFun s :=
    ((((s.pubMsg, s.bobBases), (s.pass, s.keyOut)),
      ((s.aliceSent, s.sentB), (s.takenA, s.takenB))),
     (((s.passArmed, s.announced), (s.measured, s.baDelivered)),
      ((s.answered, s.abDelivered), (s.judged, s.vbDelivered))))
  invFun p :=
    { pubMsg := p.1.1.1.1, bobBases := p.1.1.1.2, pass := p.1.1.2.1, keyOut := p.1.1.2.2,
      aliceSent := p.1.2.1.1, sentB := p.1.2.1.2, takenA := p.1.2.2.1, takenB := p.1.2.2.2,
      passArmed := p.2.1.1.1, announced := p.2.1.1.2, measured := p.2.1.2.1,
      baDelivered := p.2.1.2.2, answered := p.2.2.1.1, abDelivered := p.2.2.1.2,
      judged := p.2.2.2.1, vbDelivered := p.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩; rfl

instance : DecidableEq (SwitchState n m k ℓ t) := Classical.decEq _

instance : Fintype (SwitchState n m k ℓ t) :=
  Fintype.ofEquiv _ (SwitchState.equivTuple n m k ℓ t).symm

instance : Nonempty (SwitchState n m k ℓ t) :=
  ⟨(SwitchState.equivTuple n m k ℓ t).symm
    ((((Classical.ofNonempty, fun _ => false), (false, none)), ((false, false), (false, false))),
     (((false, none), (false, false)), ((false, false), (false, false))))⟩

def SwitchState.isHonest {n m k ℓ t : ℕ} (s : SwitchState n m k ℓ t) : Bool :=
  s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB)

/-- State-update callback for `ACQKD.SiftSecrecy.half_traceNorm_sifted_emit_le`. -/
def putOutSwitch (p : SwitchState n m k ℓ t × (Bits n × Bits n))
    (msg : AliceMsg n m k ℓ t) (θ' : BobMsg n) (pass : Bool) (keyOut : Option (Bits ℓ)) :
    SwitchState n m k ℓ t :=
  if p.1.isHonest then
    { p.1 with
      pubMsg := msg, bobBases := θ', pass, keyOut,
      sentB := true, takenA := true, takenB := true,
      announced := some p.2, measured := true }
  else
    { p.1 with
      pubMsg := msg, bobBases := θ', pass, keyOut,
      sentB := true, measured := true }

/-- State written on `B.Start` in `MDISwitch mode`. -/
def finishSwitchState (mode : SwitchMode) (p : SwitchState n m k ℓ t × (Bits n × Bits n))
    (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
    (θ' y : Bits n) (kIdeal : Bits ℓ) : SwitchState n m k ℓ t :=
  let msg := aliceMsg x θ π pa au θ'
  let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
  let keyOut := match pass with
    | true => (match mode with | .mid => aliceKey x θ π pa θ' | .ideal => some kIdeal)
    | false => none
  putOutSwitch n m k ℓ t p msg θ' pass keyOut

/-- Deterministic erasure `RunState → SwitchState` (mode-independent while `!s.measured`). -/
def eraseRunState (mode : SwitchMode) (s : RunState n m k ℓ t) : SwitchState n m k ℓ t :=
  if s.measured then
    let msg := s.msg
    let pass := s.pass
    let keyOut := match pass with
      | true => (match mode with | .mid => aliceKey s.x s.θ s.π s.pa s.θ' | .ideal => some s.kIdeal)
      | false => none
    { pubMsg := msg, bobBases := s.θ', pass, keyOut,
      aliceSent := s.aliceSent, sentB := s.sentB, takenA := s.takenA, takenB := s.takenB,
      passArmed := s.passArmed, announced := s.announced, measured := true,
      baDelivered := s.baDelivered, answered := s.answered, abDelivered := s.abDelivered,
      judged := s.judged, vbDelivered := s.vbDelivered }
  else
    { pubMsg := Classical.arbitrary (AliceMsg n m k ℓ t), bobBases := zeroBits n,
      pass := false, keyOut := none,
      aliceSent := s.aliceSent, sentB := s.sentB, takenA := s.takenA, takenB := s.takenB,
      passArmed := s.passArmed, announced := s.announced, measured := false,
      baDelivered := s.baDelivered, answered := s.answered, abDelivered := s.abDelivered,
      judged := s.judged, vbDelivered := s.vbDelivered }

def defaultSwitchState : SwitchState n m k ℓ t :=
  { pubMsg := Classical.arbitrary (AliceMsg n m k ℓ t), bobBases := zeroBits n,
    pass := false, keyOut := none,
    aliceSent := false, sentB := false, takenA := false, takenB := false,
    passArmed := false, announced := none, measured := false,
    baDelivered := false, answered := false, abDelivered := false,
    judged := false, vbDelivered := false }

def switchInit :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n ⊗ Qubits n) (SwitchState n m k ℓ t) :=
  .map ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) <|
    .pure (defaultSwitchState n m k ℓ t)

def switchHandle (mode : SwitchMode) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → SwitchState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).A j × SwitchState n m k ℓ t)
  | .inl (.inl .Start), _, s => .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        .pure (if s.vbDelivered then s.keyOut else none, { s with answered := true })
      else .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if !s.measured then
        if s.isHonest then
          .map (prepHonestQ n) <|
          .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
          .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
          .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
          .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
          .meas (Bits n) inferInstance (eprMeasAQ θ) fun x' =>
          .meas (Bits n) inferInstance (eprMeasBQ θ') fun y' =>
          .map (eprResetQ n) <|
            .pure ((), finishSwitchState n m k ℓ t mode (s, ba) x' θ π pa au θ' y' kIdeal)
        else
          match s.announced with
          | none => .pure ((), { s with sentB := true })
          | some (b, a) =>
              .map (prepAdvQ n s.takenA s.takenB b a) <|
              .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
              .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
              .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
              .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
              .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
              .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
              .meas (Bits n) inferInstance (eprMeasAQ θ) fun x' =>
              .meas (Bits n) inferInstance (eprMeasBQ θ') fun y' =>
              .map (eprResetQ n) <|
                .pure ((), finishSwitchState n m k ℓ t mode (s, (zeroBits n, zeroBits n)) x' θ π pa au θ' y' kIdeal)
      else .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered then
        .pure (s.keyOut, { s with judged := true })
      else .pure (none, s)
  | .inr (.inl .TakeA), _, s =>
      if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then
        .map (takeAQ n) <| .pure (true, { s with takenA := true })
      else
        .map (takeNothingQ n) <| .pure (false, s)
  | .inr (.inl .TakeB), _, s =>
      if s.sentB && !s.takenB && s.announced.isNone then
        .map (takeBQ n) <| .pure (true, { s with takenB := true })
      else
        .map (takeNothingQ n) <| .pure (false, s)
  | .inr (.inl .Announce), ba, s =>
      if s.announced.isNone && !s.passArmed then
        .pure ((), { s with announced := some ba })
      else .pure ((), s)
  | .inr (.inl .Pass), _, s =>
      if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then
        .pure ((), { s with passArmed := true })
      else .pure ((), s)
  | .inr (.inr (.inl .Read)), _, s => .pure (if s.answered then some s.pubMsg else none, s)
  | .inr (.inr (.inl .Deliver)), _, s => .pure ((), { s with abDelivered := s.abDelivered || s.answered })
  | .inr (.inr (.inr (.inl .Read))), _, s => .pure (if s.measured then some s.bobBases else none, s)
  | .inr (.inr (.inr (.inl .Deliver))), _, s => .pure ((), { s with baDelivered := s.baDelivered || s.measured })
  | .inr (.inr (.inr (.inr .Read))), _, s => .pure (if s.judged then some s.pass else none, s)
  | .inr (.inr (.inr (.inr .Deliver))), _, s => .pure ((), { s with vbDelivered := s.vbDelivered || s.judged })

abbrev MDISwitch (mode : SwitchMode) :
    HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := SwitchState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := switchInit n m k ℓ t
  handle := switchHandle n m k ℓ t mode

set_option maxHeartbeats 800000 in
/-- Exact `0`-error deterministic erasure `MDIDeferAll mode ⟶ MDISwitch mode`. -/
def deferAllToSwitchHomOn (mode : SwitchMode) :
    AC.Resource.HomOn (MDIDeferAll n m k ℓ t mode).res (MDISwitch n m k ℓ t mode).res :=
  HSystem.hom_of_inv_both (MDIDeferAll n m k ℓ t mode) (MDISwitch n m k ℓ t mode)
    runInv (defaultRunState n m k ℓ t) (by simp [defaultRunState, runInv])
    (fun s => writeP (eraseRunState n m k ℓ t mode s) (Qubits n ⊗ Qubits n))
    (deferAll_inv_init n m k ℓ t mode)
    (by
      dsimp only [MDIDeferAll, MDISwitch, deferAllInit, switchInit, defaultRunState,
        defaultSwitchState, HSystem.initM]
      simp only [HProg.eval_map, HProg.eval_pure, eraseRunState, Bool.false_eq_true, ↓reduceIte])
    (fun j q s hs => ⟨deferAll_inv_step n m k ℓ t mode j q s hs, by
      letI := (PostI n m k ℓ t).canQ j
      letI := (PostI n m k ℓ t).canA j
      rw [(MDISwitch n m k ℓ t mode).step_written j q (eraseRunState n m k ℓ t mode s)]
      rcases hs with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases hms : s.measured
      · have hbaF : s.baDelivered = false := by cases h : s.baDelivered; rfl; cases hms.symm.trans (hbaM h)
        have hanF : s.answered = false := by cases h : s.answered; rfl; cases hbaF.symm.trans (hanAB h).2
        have habF : s.abDelivered = false := by cases h : s.abDelivered; rfl; cases hanF.symm.trans (habAn h)
        have hjdF : s.judged = false := by cases h : s.judged; rfl; cases hms.symm.trans (hjdMAb h).1
        have hvbF : s.vbDelivered = false := by cases h : s.vbDelivered; rfl; cases hjdF.symm.trans (hvbJ h)
        rcases j with (a | b) | (em | eab | eba | evb)
        · cases a
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, Bool.false_eq_true, ↓reduceIte]
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, hbaF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · cases b
          · dsimp only [MDIDeferAll, MDISwitch, deferAllHandle, switchHandle]
            by_cases hHon : s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB)
            · simp only [eraseRunState, SwitchState.isHonest, hms, hHon, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas,
                HProg.eval_pure, finishSwitchState, putOutSwitch, RunState.msg, RunState.pass,
                RunState.finish]
            · simp only [eraseRunState, SwitchState.isHonest, hms, hHon, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte]
              cases hann : s.announced with
              | none =>
                simp only [HProg.eval_pure, eraseRunState, hms, Bool.false_eq_true, ↓reduceIte]
              | some ba =>
                rcases ba with ⟨b0, a0⟩
                simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                  eraseRunState, finishSwitchState, putOutSwitch, SwitchState.isHonest, hHon, hann,
                  Bool.false_eq_true, ↓reduceIte, RunState.msg, RunState.pass, RunState.finish,
                  comp_sample_hom, Option.isNone_some, Bool.and_false, Bool.false_and]
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · cases em <;> dsimp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle] <;>
            simp only [eraseRunState, hms, Bool.false_eq_true, ↓reduceIte] <;>
            split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, eraseRunState, hms,
              Bool.false_eq_true, ↓reduceIte]
        · cases eab
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, hanF, Bool.false_eq_true, ↓reduceIte]
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, hanF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        · cases eba
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, Bool.false_eq_true, ↓reduceIte]
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        · cases evb
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, hjdF, Bool.false_eq_true, ↓reduceIte]
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, hms, hjdF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      · rcases j with (a | b) | (em | eab | eba | evb)
        · cases a
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              HProg.eval_pure, eraseRunState, RunState.msg, RunState.pass, RunState.finish,
              hms, ↓reduceIte]
          · dsimp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle]
            simp only [eraseRunState, hms, ↓reduceIte]
            cases h1 : (s.aliceSent && s.baDelivered)
            · simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, eraseRunState,
                RunState.msg, RunState.pass, RunState.finish, hms]
            · simp only [↓reduceIte, HProg.eval_pure, eraseRunState,
                RunState.msg, RunState.pass, RunState.finish, hms]
              cases hvb : s.vbDelivered <;>
                cases hp : (bobFinish (ℓ := ℓ) s.y s.θ' (aliceMsg s.x s.θ s.π s.pa s.au s.θ')).1 <;>
                cases mode <;>
                simp only [RunState.aKey, SwitchMode.toRunMode, hvb, hp, Bool.true_and,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte, RunState.msg, RunState.pass,
                  RunState.finish]
        · cases b
          · simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
              eraseRunState, RunState.msg, RunState.pass, RunState.finish, hms, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
          · dsimp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle]
            simp only [eraseRunState, hms, Bool.true_and, ↓reduceIte]
            cases hab : s.abDelivered
            · simp only [hab, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, eraseRunState,
                RunState.msg, RunState.pass, RunState.finish, hms]
            · cases hp : (bobFinish (ℓ := ℓ) s.y s.θ' (aliceMsg s.x s.θ s.π s.pa s.au s.θ')).1 <;>
                cases mode <;>
                simp only [hab, RunState.bKey, SwitchMode.toRunMode, hp, Bool.false_eq_true,
                  ↓reduceIte, HProg.eval_pure, eraseRunState, RunState.msg, RunState.pass,
                  RunState.finish, hms]
        · have hannN : s.announced.isNone = false := Option.isNone_eq_false_iff.mpr (hmsA hms)
          cases em <;>
            (dsimp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle];
             simp only [eraseRunState, hms, hannN, Bool.and_false, Bool.false_and,
               Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure,
               RunState.msg, RunState.pass, RunState.finish])
        · cases eab <;> simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
            HProg.eval_pure, eraseRunState, RunState.msg, RunState.pass, RunState.finish, hms, ↓reduceIte]
        · cases eba <;> simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
            HProg.eval_pure, eraseRunState, RunState.msg, RunState.pass, RunState.finish, hms, ↓reduceIte]
        · cases evb <;> simp only [MDIDeferAll, MDISwitch, deferAllHandle, runBothHandle, switchHandle,
            HProg.eval_pure, eraseRunState, RunState.msg, RunState.pass, RunState.finish, hms, ↓reduceIte]⟩)

theorem obs_both_eq_switch (mode : SwitchMode)
    (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    (AC.attach D ((MDIRunBoth mode.toRunMode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
    (AC.attach D ((MDISwitch n m k ℓ t mode).res.restrict (postRel n m k ℓ t))).obs := by
  let hBoth := (deferAllToBothHomOn n m k ℓ t mode).restrict (postRel n m k ℓ t)
  let hSw := (deferAllToSwitchHomOn n m k ℓ t mode).restrict (postRel n m k ℓ t)
  exact (hBoth.normalHom.under D).obs_eq.symm.trans
    ((hBoth.normalSelf.under D).obs_eq.trans
      ((hSw.normalSelf.under D).obs_eq.symm.trans (hSw.normalHom.under D).obs_eq))

/-! ## Step 3: Phase-switch distance bound on `MDISwitch` -/

abbrev switchInitM :
    𝟙_ QSys ⟶ AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  (MDISwitch n m k ℓ t .mid).initM

abbrev switchStep (mode : SwitchMode) (j : (PostI n m k ℓ t).Port) :
    (PostI n m k ℓ t).iface.In j ⊗ (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) ⟶
    (PostI n m k ℓ t).iface.Out j ⊗ (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) :=
  (MDISwitch n m k ℓ t mode).stepM j

abbrev bStartPort : (PostI n m k ℓ t).Port := .inl (.inr .Start)

private theorem blk_stepMM_switch_eq_zero (mode : SwitchMode)
    (P : SwitchState n m k ℓ t → Prop)
    (j : (PostI n m k ℓ t).Port) (s s' : SwitchState n m k ℓ t) (hs' : ¬ P s')
    (hP : ∀ q, HProgAll (fun r => P r.2) ((MDISwitch n m k ℓ t mode).handle j q s))
    (A : QSys)
    (M : Matrix ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys)
      ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ) :
    blk (A := A ⊗ (PostI n m k ℓ t).iface.Out j) (Q := Qubits n ⊗ Qubits n) s'
      (stepMM (P := (PostI n m k ℓ t).iface)
        (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
        (switchStep n m k ℓ t mode) j A (inject s M)) = 0 := by
  let _ := A.fintype; let _ := A.decEq
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  have hinj := stepMM_inject_eq (P := (PostI n m k ℓ t).iface) (X := SwitchState n m k ℓ t)
    (Q := Qubits n ⊗ Qubits n) (switchStep n m k ℓ t mode) j A s M
  rw [hinj,
    show switchStep n m k ℓ t mode j = (MDISwitch n m k ℓ t mode).stepM j from rfl,
    ← writeP_eq_atState, hsys_atState_stepM (MDISwitch n m k ℓ t mode) j s]
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hreassoc :
      ((α_ A (𝟙_ QSys) ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          (A ◁ ((λ_ ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            ((MDISwitch n m k ℓ t mode).handle j q s).eval fun r =>
              writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) ≫
        (α_ A ((PostI n m k ℓ t).iface.Out j)
          (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv =
      ((α_ A (𝟙_ QSys) ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          (A ◁ (λ_ ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom)) ≫
        (A ◁ (((MDISwitch n m k ℓ t mode).handle j q s).eval fun r =>
          writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫
        (α_ A ((PostI n m k ℓ t).iface.Out j)
          (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hreassoc]
  exact blk_hprog_eval_eq_zero ((PostI n m k ℓ t).qOut j) P s' hs' A _ _ (hP q) _

/-- Basis-independent CPTP preparation on `Qubits n ⊗ Qubits n` for a triggered `SwitchState`. -/
def prepQFor (s : SwitchState n m k ℓ t) : Qubits n ⊗ Qubits n ⟶ Qubits n ⊗ Qubits n :=
  if s.isHonest then
    AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ eprN n
  else
    match s.announced with
    | none => 𝟙 (Qubits n ⊗ Qubits n)
    | some (b, a) =>
        (if s.takenA then 𝟙 (Qubits n) else AC.Affine.discard (Qubits n) ≫ maxMixedN n) ⊗ₘ
        (if s.takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n)

private theorem whiskerLeft_prepQFor_hon (s : SwitchState n m k ℓ t) (h : s.isHonest = true) :
    𝟙_ QSys ◁ prepQFor n m k ℓ t s = prepHonestQ n := by
  simp [prepQFor, prepHonestQ, h]

private theorem whiskerLeft_prepQFor_adv (s : SwitchState n m k ℓ t) (h : s.isHonest = false)
    (b a : Bits n) (ha : s.announced = some (b, a)) :
    𝟙_ QSys ◁ prepQFor n m k ℓ t s = prepAdvQ n s.takenA s.takenB b a := by
  simp [prepQFor, prepAdvQ, h, ha]

/-- Helper: applying a CPTP preparation `prepQ : Qubits n ⊗ Qubits n ⟶ Qubits n ⊗ Qubits n`
before `measAB_step` in `stepMM` is equivalent to evaluating `measAB_step` on the prepared block
`mm ((E ⊗ AC.reg QSys Unit) ◁ prepQ) M`. -/
private theorem stepMM_prep_measAB {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [CanHold QSys X] {E : QSys} (n m k ℓ t : ℕ) (s : X)
    (prepQ : Qubits n ⊗ Qubits n ⟶ Qubits n ⊗ Qubits n)
    (g : Bits n → Bits n → TestSet m k → Seed m ℓ → Seed m t → Bits n → Bits n → Bits ℓ → X)
    (step : AC.reg QSys Unit ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n)) ⟶
      AC.reg QSys Unit ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n)))
    (hst : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ step =
      AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
        (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
        (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          ((HProg.map (𝟙_ QSys ◁ prepQ) <|
            HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
            HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
            HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
            HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
            HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
            HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
            HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
            HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
            HProg.map (eprResetQ n) <|
              HProg.pure ((), g x θ π pa au θ' y kIdeal)).eval
            (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))))
    {M : Matrix ((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n) : QSys)
      ((E ⊗ AC.reg QSys Unit) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ}
    (hM : M.PosSemidef) :
    let M' := QSys.mm ((E ⊗ AC.reg QSys Unit) ◁ prepQ) M
    let hM' : M'.PosSemidef := QSys.mm_posSemidef _ hM
    QSys.mm ((α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        (E ◁ step) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv)
      (inject s M) =
    (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
      Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
      ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
        ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
          emitVacMat n (g x θ π pa au θ' y kIdeal)
            (postMeas (postMeas (toABEHerm n hM') (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
  intro M' hM'
  -- Build a pure `measAB` step (without `prepQ`) and factor `prepQ` out on the left!
  let measProg : HProg (QIface.empty (C := QSys))
      (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) (Unit × X) :=
    HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
    HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
    HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
    HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
    HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
    HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
    HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
    HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
    HProg.map (eprResetQ n) <|
      HProg.pure ((), g x θ π pa au θ' y kIdeal)
  let measStep : AC.reg QSys Unit ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n)) ⟶
      AC.reg QSys Unit ⊗ (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n)) :=
    (AC.reg QSys Unit ◁ (AC.Affine.discard (AC.reg QSys X) ▷ (Qubits n ⊗ Qubits n))) ≫
    (AC.reg QSys Unit ◁ (λ_ (Qubits n ⊗ Qubits n)).hom) ≫
    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
      (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
        (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
      (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        measProg.eval (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))
  have hmeasStep : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ measStep =
      AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
        (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
        (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          measProg.eval (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) := by
    dsimp only [measStep]
    rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    have hwd : writeP s (Qubits n ⊗ Qubits n) ≫
        (AC.Affine.discard (AC.reg QSys X) ▷ (Qubits n ⊗ Qubits n)) ≫
        (λ_ (Qubits n ⊗ Qubits n)).hom = 𝟙 (Qubits n ⊗ Qubits n) := by
      unfold writeP
      rw [← Category.assoc, Category.assoc (λ_ _).inv, ← MonoidalCategory.comp_whiskerRight,
        (AC.Affine.discard_unique (AC.Register.point s ≫ AC.Affine.discard (AC.reg QSys X))).trans
          (AC.Affine.discard_unique (𝟙 (𝟙_ QSys))).symm,
        MonoidalCategory.id_whiskerRight, Category.comp_id, Iso.inv_hom_id]
    rw [Category.assoc (writeP _ _), hwd, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hcase_right : ∀ {A_src L R R' D : QSys} {Y : Type} [Fintype Y] [DecidableEq Y] [CanHold QSys Y]
      (f : A_src ⟶ L ⊗ (AC.reg QSys Y ⊗ R)) (g : R ⟶ R') (k : Y → (L ⊗ R' ⟶ D)),
      AC.Register.case (L := L) (R := R') (f ≫ (𝟙 L ⊗ₘ (AC.reg QSys Y ◁ g))) k =
      AC.Register.case (L := L) (R := R) f (fun y => (L ◁ g) ≫ k y) := by
    intro A_src L R R' D Y _ _ _ f g k
    apply QSys.hom_ext
    change mm _ = mm _
    refine LinearMap.ext fun N => ?_
    simp only [QSys.register_case, QSys.mm_case, QSys.caseMap, LinearMap.sum_apply,
      LinearMap.comp_apply, QSys.mm_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hnat := LinearMap.congr_fun
      (select_natural (X := (AC.reg QSys Y).carrier) (L := L.carrier) (L' := L.carrier)
        (R := R.carrier) (R' := R'.carrier) y (MatrixMap.id L.carrier ℂ) (mm g)) (mm f N)
    simp only [LinearMap.comp_apply] at hnat
    have h1 : mm (𝟙 L ⊗ₘ (AC.reg QSys Y ◁ g)) =
        MatrixMap.id L.carrier ℂ ⊗ₖₘ (MatrixMap.id (AC.reg QSys Y).carrier ℂ ⊗ₖₘ mm g) := by
      simp only [mm_tensorHom, mm_whiskerLeft, mm_id]; convert rfl
    have h2 : mm (L ◁ g) = MatrixMap.id L.carrier ℂ ⊗ₖₘ mm g := mm_whiskerLeft L g
    rw [h1, h2, hnat]
  have hfac : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ step =
      (AC.reg QSys Unit ◁ prepQ) ≫ (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ measStep := by
    rw [hst, hmeasStep, AC.Register.comp_case]
    have hm : (AC.reg QSys Unit ◁ prepQ) ≫
        (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv) =
        (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv) ≫
        (𝟙 (𝟙_ QSys) ⊗ₘ (AC.reg QSys Unit ◁ (𝟙_ QSys ◁ prepQ))) := by
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.whisker_exchange]
      dsimp only [qObj]
      rw [Category.assoc, Category.assoc, associator_naturality_right_assoc, leftUnitor_inv_naturality]
      simp only [MonoidalCategory.id_tensorHom, Category.assoc]
    rw [hm, hcase_right]
    refine congrArg (AC.Register.case _) (funext fun _ => ?_)
    simp only [HProg.eval_map, ← leftUnitor_naturality_assoc, Category.assoc]
    rfl
  rw [inject_eq_mm_atState, ← writeP_eq_atState, ← LinearMap.comp_apply, ← QSys.mm_comp]
  have hpush :
      ((E ⊗ AC.reg QSys Unit) ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        (E ◁ step) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv =
      ((E ⊗ AC.reg QSys Unit) ◁ prepQ) ≫
        ((E ⊗ AC.reg QSys Unit) ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        (E ◁ measStep) ≫
        (α_ E (AC.reg QSys Unit) (AC.reg QSys X ⊗ (Qubits n ⊗ Qubits n))).inv := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hfac,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← associator_naturality_right_assoc]
  rw [hpush, QSys.mm_comp, LinearMap.comp_apply, QSys.mm_comp, LinearMap.comp_apply,
    writeP_eq_atState, ← inject_eq_mm_atState]
  exact stepMM_measAB_block (X := X) (E := E) n m k ℓ t s g measStep hmeasStep hM'

set_option maxHeartbeats 1200000 in
theorem dist_switch_mid_ideal_raw
    (hQI : QIFacts) (hSamp : SamplingBound)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (D : AC.Distinguisher (PostI n m k ℓ t).iface) :
    |((AC.attach D (MDISwitch n m k ℓ t .mid).res).obs) -
     ((AC.attach D (MDISwitch n m k ℓ t .ideal).res).obs)| ≤
      epsPA m ℓ t ν + 2 * epsPE m k ν := by
  let W₁ := resToConv (MDISwitch n m k ℓ t .mid).res
  let W₂ := resToConv (MDISwitch n m k ℓ t .ideal).res
  have h1 : W₁.toRes = ⟨_, switchInitM n m k ℓ t, switchStep n m k ℓ t .mid⟩ := rfl
  have h2 : W₂.toRes = ⟨_, switchInitM n m k ℓ t, switchStep n m k ℓ t .ideal⟩ := rfl
  let Switched : SwitchState n m k ℓ t → Prop := fun s => s.measured = true
  let Triggered : SwitchState n m k ℓ t → Prop :=
    fun s => s.measured = false ∧ (s.isHonest = true ∨ s.announced.isSome = true)
  have hdisj : ∀ s, Triggered s → ¬ Switched s := fun s ht hs =>
    Bool.false_ne_true (ht.1.symm.trans hs)
  have hpin_init : switchInitM n m k ℓ t ≫
      pinX (SwitchState n m k ℓ t) (Qubits n ⊗ Qubits n) = switchInitM n m k ℓ t :=
    hsys_pinX_init (MDISwitch n m k ℓ t .mid)
  have hpin_step₂ : ∀ j, switchStep n m k ℓ t .ideal j ≫
      ((PostI n m k ℓ t).iface.Out j ◁ pinX (SwitchState n m k ℓ t) (Qubits n ⊗ Qubits n)) =
      ((PostI n m k ℓ t).iface.In j ◁ pinX (SwitchState n m k ℓ t) (Qubits n ⊗ Qubits n)) ≫
      switchStep n m k ℓ t .ideal j :=
    fun j => hsys_pinX_step (MDISwitch n m k ℓ t .ideal) j
  have hhandle_eq : ∀ j q s, (j ≠ bStartPort n m k ℓ t ∨ ¬ Triggered s) →
      switchHandle n m k ℓ t .mid j q s = switchHandle n m k ℓ t .ideal j q s := by
    intro j q s h
    rcases j with (a | b) | (em | eab | eba | evb)
    · cases a <;> rfl
    · cases b
      · dsimp only [switchHandle]
        have hnt : ¬ Triggered s := h.resolve_left (fun hc => hc rfl)
        cases hm : s.measured
        · cases hh : s.isHonest
          · cases ha : s.announced
            · simp [hm, hh, ha]
            · exfalso; exact hnt ⟨hm, Or.inr (by simp [ha])⟩
          · exfalso; exact hnt ⟨hm, Or.inl hh⟩
        · simp [hm]
      · rfl
    · cases em <;> rfl
    · cases eab <;> rfl
    · cases eba <;> rfl
    · cases evb <;> rfl
  have hagree_other : ∀ j s, (j ≠ bStartPort n m k ℓ t ∨ ¬ Triggered s) →
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        switchStep n m k ℓ t .mid j =
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        switchStep n m k ℓ t .ideal j := by
    intro j s h
    dsimp only [switchStep]
    rw [← writeP_eq_atState (X := SwitchState n m k ℓ t),
      hsys_atState_stepM (MDISwitch n m k ℓ t .mid) j s,
      hsys_atState_stepM (MDISwitch n m k ℓ t .ideal) j s]
    congr 1; funext q
    change (λ_ _).hom ≫ ((switchHandle n m k ℓ t .mid j q s).eval _) =
      (λ_ _).hom ≫ ((switchHandle n m k ℓ t .ideal j q s).eval _)
    rw [hhandle_eq j q s h]
  have hagree_sw : ∀ j s, Switched s →
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        switchStep n m k ℓ t .mid j =
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        switchStep n m k ℓ t .ideal j :=
    fun j s hs => hagree_other j s (Or.inr fun ht => hdisj s ht hs)
  have hstay_sw : ∀ j s s' (A : QSys)
      (M : Matrix ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys)
        ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ),
      Switched s → ¬ Switched s' →
      blk (A := A ⊗ (PostI n m k ℓ t).iface.Out j) (Q := Qubits n ⊗ Qubits n) s'
        (stepMM (switchStep n m k ℓ t .ideal) j A (inject s M)) = 0 := by
    intro j s s' A M hs hs'
    refine blk_stepMM_switch_eq_zero n m k ℓ t .ideal Switched j s s' hs' (fun q => ?_) A M
    rcases j with (a | b) | (em | eab | eba | evb)
    · cases a
      · dsimp only [MDISwitch, switchHandle, HProgAll]; exact hs
      · dsimp only [MDISwitch, switchHandle]; split_ifs <;> exact hs
    · cases b
      · have hsm : s.measured = true := hs
        dsimp only [MDISwitch, switchHandle]
        simp only [hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hs
      · dsimp only [MDISwitch, switchHandle]; split_ifs <;> exact hs
    · cases em <;> (dsimp only [MDISwitch, switchHandle]; split_ifs <;> exact hs)
    · cases eab <;> (dsimp only [MDISwitch, switchHandle, HProgAll]; exact hs)
    · cases eba <;> (dsimp only [MDISwitch, switchHandle, HProgAll]; exact hs)
    · cases evb <;> (dsimp only [MDISwitch, switchHandle, HProgAll]; exact hs)
  have henter₂ : ∀ s s' (A : QSys)
      (M : Matrix ((A ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗ (Qubits n ⊗ Qubits n) : QSys)
        ((A ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ),
      Triggered s → ¬ Switched s' →
      blk (A := A ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n) s'
        (stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
          (switchStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) A (inject s M)) = 0 := by
    intro s s' A M ht hs'
    refine blk_stepMM_switch_eq_zero n m k ℓ t .ideal Switched
      (bStartPort n m k ℓ t) s s' hs' (fun q => ?_) A M
    dsimp only [MDISwitch, switchHandle, bStartPort]
    simp only [ht.1, Bool.not_false, ↓reduceIte]
    cases hh : s.isHonest
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : s.announced.isSome = true := ht.2.resolve_left (by simp [hh])
      cases hann : s.announced with
      | none => simp [hann] at ha
      | some ba =>
        intro _ _ _ _ _ _ _ _
        simp [HProgAll, Switched, finishSwitchState, putOutSwitch, hh]
    · simp only [↓reduceIte]
      intro _ _ _ _ _ _ _ _ _
      simp [HProgAll, Switched, finishSwitchState, putOutSwitch, hh]
  have hswitch : ∀ (E : QSys)
      (τ : HermitianMat (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
        (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ),
      SubNormalized τ →
      mm ((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ◁
        pinX (SwitchState n m k ℓ t) (Qubits n ⊗ Qubits n)) τ.mat = τ.mat →
      (∀ s, ¬ Triggered s →
        blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
          (Q := Qubits n ⊗ Qubits n) s τ.mat = 0) →
      (1 / 2 : ℝ) *
        (stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
           (switchStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ.mat -
         stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
           (switchStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ.mat).traceNorm ≤
        epsPA m ℓ t ν + 2 * epsPE m k ν := by
    intro E τ hτ_sub hτ_pin hτ_supp
    let _ := E.fintype
    let _ := E.decEq
    have hτ_psd : τ.mat.PosSemidef := HermitianMat.zero_le_iff.mp hτ_sub.1
    let SA : Finset (SwitchState n m k ℓ t) := Finset.univ.filter fun s =>
      s.measured = false ∧ (s.isHonest = true ∨ s.announced.isSome = true)
    have hsplit : τ.mat = ∑ s ∈ SA, inject (X := SwitchState n m k ℓ t)
        (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
        s (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
          (Q := Qubits n ⊗ Qubits n) s τ.mat) := by
      conv_lhs => rw [← hτ_pin, mm_pinX_eq]
      have hsubE : (AC.reg QSys (SwitchState n m k ℓ t)).fintype =
          (inferInstance : Fintype (SwitchState n m k ℓ t)) := Subsingleton.elim _ _
      have hconv : (∑ s : AC.reg QSys (SwitchState n m k ℓ t),
          inject (X := SwitchState n m k ℓ t)
            (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
            s (blk s τ.mat)) =
          ∑ s : SwitchState n m k ℓ t,
            inject (X := SwitchState n m k ℓ t)
              (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
              s (blk s τ.mat) :=
        Finset.sum_congr (by rw [hsubE]) fun _ _ => rfl
      rw [hconv]
      refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hnot => ?_).symm
      have hnt : ¬ Triggered s := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      rw [hτ_supp s hnt]
      exact map_zero (injectLM s)
    let prepBlk (s : SwitchState n m k ℓ t) :=
      QSys.mm ((E ⊗ AC.reg QSys Unit) ◁ prepQFor n m k ℓ t s)
        (blk (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s τ.mat)
    have hprep_psd : ∀ s, (prepBlk s).PosSemidef := fun s =>
      QSys.mm_posSemidef _ (blk_posSemidef (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s hτ_psd)
    have hprep_tr : ∀ s, (prepBlk s).trace = (blk (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s τ.mat).trace :=
      fun s => ((E ⊗ AC.reg QSys Unit) ◁ prepQFor n m k ℓ t s).TP _
    let defaultBA : Bits n × Bits n := (zeroBits n, zeroBits n)
    let SA' : Finset (SwitchState n m k ℓ t × (Bits n × Bits n)) :=
      ((SA.filter fun s => s.isHonest = true) ×ˢ (Finset.univ : Finset (Bits n × Bits n))) ∪
      ((SA.filter fun s => s.isHonest = false) ×ˢ {defaultBA})
    let blkHerm' : (SwitchState n m k ℓ t × (Bits n × Bits n)) →
        HermitianMat (Bits n × (Bits n × E)) ℂ := fun p =>
      if p.1.isHonest then
        ((Fintype.card (Bits n × Bits n) : ℝ)⁻¹) • toABEHerm n (hprep_psd p.1)
      else
        toABEHerm n (hprep_psd p.1)
    have hnn' : ∀ p ∈ SA', 0 ≤ blkHerm' p := fun p _ => by
      dsimp only [blkHerm']
      split_ifs
      · exact smul_nonneg (by positivity) (HermitianMat.zero_le_iff.mpr (toABE_posSemidef n (hprep_psd p.1)))
      · exact HermitianMat.zero_le_iff.mpr (toABE_posSemidef n (hprep_psd p.1))
    have hdisjSA : Disjoint
        ((SA.filter fun s => s.isHonest = true) ×ˢ (Finset.univ : Finset (Bits n × Bits n)))
        ((SA.filter fun s => s.isHonest = false) ×ˢ {defaultBA}) := by
      rw [Finset.disjoint_left]
      intro ⟨s, ba⟩ h1 h2
      have ht := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hf := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      exact Bool.false_ne_true (hf.symm.trans ht)
    have hwA_le : (∑ p ∈ SA', (blkHerm' p).trace) ≤ 1 := by
      have htr1 : τ.mat.trace.re ≤ 1 := by
        have := hτ_sub.2; rwa [HermitianMat.trace_eq_re_trace] at this
      have hsum : (∑ p ∈ SA', (blkHerm' p).trace) = τ.mat.trace.re := by
        rw [Finset.sum_union hdisjSA, Finset.sum_product, Finset.sum_product]
        have h1 : (∑ s ∈ SA.filter (fun s => s.isHonest = true),
            ∑ ba : Bits n × Bits n, (blkHerm' (s, ba)).trace) =
            ∑ s ∈ SA.filter (fun s => s.isHonest = true), (blk (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hh : s.isHonest = true := (Finset.mem_filter.mp hs).2
          simp only [blkHerm', hh, ↓reduceIte, HermitianMat.trace_smul]
          change (∑ _ba : Bits n × Bits n,
            ((Fintype.card (Bits n × Bits n) : ℝ)⁻¹ * (toABEHerm n (hprep_psd s)).trace)) = _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hne : (Fintype.card (Bits n × Bits n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, HermitianMat.trace_eq_re_trace]
          change (toABE n (prepBlk s)).trace.re = _
          rw [toABE_trace, hprep_tr]
        have h2 : (∑ s ∈ SA.filter (fun s => s.isHonest = false),
            ∑ ba ∈ ({defaultBA} : Finset (Bits n × Bits n)), (blkHerm' (s, ba)).trace) =
            ∑ s ∈ SA.filter (fun s => s.isHonest = false), (blk (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hh : s.isHonest = false := (Finset.mem_filter.mp hs).2
          simp only [blkHerm', hh, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton,
            HermitianMat.trace_eq_re_trace]
          change (toABE n (prepBlk s)).trace.re = _
          rw [toABE_trace, hprep_tr]
        rw [h1, h2]
        have hpart := Finset.sum_filter_add_sum_filter_not SA (fun s => s.isHonest = true)
          (fun s => (blk (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re)
        have hfiltF : SA.filter (fun s => ¬ s.isHonest = true) = SA.filter (fun s => s.isHonest = false) := by
          ext s; simp
        rw [← hfiltF, hpart]
        conv_rhs => rw [hsplit, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [trace_inject]
      linarith
    -- Step-block evaluation on honest and adversarial blocks
    have hstep_adv : ∀ (mode : SwitchMode) (s : SwitchState n m k ℓ t),
        s ∈ SA → s.isHonest = false →
        stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
          (switchStep n m k ℓ t mode) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)) =
        (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
          Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
          ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
            ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
              emitVacMat n (finishSwitchState n m k ℓ t mode (s, defaultBA) x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm' (s, defaultBA)) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
      intro mode s hs hhon
      have hmem := (Finset.mem_filter.mp hs).2
      have hannSome : s.announced.isSome = true := hmem.2.resolve_left (by simp [hhon])
      rcases Option.isSome_iff_exists.mp hannSome with ⟨⟨b0, a0⟩, hann⟩
      have hst : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
          switchStep n m k ℓ t mode (bStartPort n m k ℓ t) =
        AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
          (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
            (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
          (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            ((HProg.map (𝟙_ QSys ◁ prepQFor n m k ℓ t s) <|
              HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
              HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
              HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
              HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
              HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
              HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
              HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
              HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
              HProg.map (eprResetQ n) <|
                HProg.pure ((), finishSwitchState n m k ℓ t mode (s, defaultBA) x θ π pa au θ' y kIdeal)).eval
              (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) := by
        have h0 := hsys_atState_stepM (MDISwitch n m k ℓ t mode) (bStartPort n m k ℓ t) s
        dsimp only [switchStep, MDISwitch, switchHandle] at h0 ⊢
        simp only [hmem.1, hhon, hann, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h0
        rw [h0]
        refine congrArg (AC.Register.case _) (funext fun _ =>
          congrArg ((λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫ ·)
            (congrArg (fun p => HProg.eval p _) ?_))
        rw [whiskerLeft_prepQFor_adv n m k ℓ t s hhon b0 a0 hann]
      dsimp only [stepMM, blkHerm']
      simp only [hhon, Bool.false_eq_true, ↓reduceIte]
      let sStep : AC.reg QSys Unit ⊗ (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) ⟶
          AC.reg QSys Unit ⊗ (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) :=
        switchStep n m k ℓ t mode (bStartPort n m k ℓ t)
      have hres := stepMM_prep_measAB (X := SwitchState n m k ℓ t) (E := E) n m k ℓ t s
        (prepQFor n m k ℓ t s)
        (fun x θ π pa au θ' y kIdeal => finishSwitchState n m k ℓ t mode (s, defaultBA) x θ π pa au θ' y kIdeal)
        sStep hst
        (blk_posSemidef (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s hτ_psd)
      have hlhs_eq : stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
          (switchStep n m k ℓ t mode) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)) =
          (QSys.mm ((α_ E (AC.reg QSys Unit) (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            (E ◁ sStep) ≫
            (α_ E (AC.reg QSys Unit) (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv))
            (inject s (blk s τ.mat)) := by
        dsimp only [stepMM, sStep, bStartPort, PostI, KeyH, QIface.sum, QIface.ofCIface, QIface.iface, packQ, qObj]
      rw [hlhs_eq, hres]
    have hstep_hon : ∀ (mode : SwitchMode) (s : SwitchState n m k ℓ t),
        s ∈ SA → s.isHonest = true →
        stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
          (switchStep n m k ℓ t mode) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)) =
        ∑ ba : Bits n × Bits n,
          (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
            Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
          ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
            ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
              emitVacMat n (finishSwitchState n m k ℓ t mode (s, ba) x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm' (s, ba)) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
      intro mode s hs hhon
      have hmem := (Finset.mem_filter.mp hs).2
      -- Pull the `ba` draw out as a uniform average of per-`ba` `stepMM_prep_measAB` steps
      let stepBA (ba : Bits n × Bits n) :
          AC.reg QSys Unit ⊗ (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) ⟶
          AC.reg QSys Unit ⊗ (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) :=
        (AC.reg QSys Unit ◁ (AC.Affine.discard (AC.reg QSys (SwitchState n m k ℓ t)) ▷ (Qubits n ⊗ Qubits n))) ≫
        (AC.reg QSys Unit ◁ (λ_ (Qubits n ⊗ Qubits n)).hom) ≫
        AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
          (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
            (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
          (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            ((HProg.map (𝟙_ QSys ◁ prepQFor n m k ℓ t s) <|
              HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
              HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
              HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
              HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
              HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
              HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
              HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
              HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
              HProg.map (eprResetQ n) <|
                HProg.pure ((), finishSwitchState n m k ℓ t mode (s, ba) x θ π pa au θ' y kIdeal)).eval
              (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))))
      have hstBA : ∀ ba, (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ stepBA ba =
          AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
            (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
              (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
            (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
              ((HProg.map (𝟙_ QSys ◁ prepQFor n m k ℓ t s) <|
                HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
                HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
                HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
                HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
                HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
                HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
                HProg.meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
                HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
                HProg.map (eprResetQ n) <|
                  HProg.pure ((), finishSwitchState n m k ℓ t mode (s, ba) x θ π pa au θ' y kIdeal)).eval
                (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) := fun ba => by
        dsimp only [stepBA]
        rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          ← MonoidalCategory.whiskerLeft_comp]
        have hwd : writeP s (Qubits n ⊗ Qubits n) ≫
            (AC.Affine.discard (AC.reg QSys (SwitchState n m k ℓ t)) ▷ (Qubits n ⊗ Qubits n)) ≫
            (λ_ (Qubits n ⊗ Qubits n)).hom = 𝟙 (Qubits n ⊗ Qubits n) := by
          unfold writeP
          rw [← Category.assoc, Category.assoc (λ_ _).inv, ← MonoidalCategory.comp_whiskerRight,
            (AC.Affine.discard_unique (AC.Register.point s ≫ AC.Affine.discard (AC.reg QSys (SwitchState n m k ℓ t)))).trans
              (AC.Affine.discard_unique (𝟙 (𝟙_ QSys))).symm,
            MonoidalCategory.id_whiskerRight, Category.comp_id, Iso.inv_hom_id]
        rw [Category.assoc (writeP _ _), hwd, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      have havg : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
            switchStep n m k ℓ t mode (bStartPort n m k ℓ t) =
          ACLang.sample (Bits n × Bits n) fun ba =>
            (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ stepBA ba := by
        have h0 := hsys_atState_stepM (MDISwitch n m k ℓ t mode) (bStartPort n m k ℓ t) s
        dsimp only [switchStep, MDISwitch, switchHandle] at h0 ⊢
        simp only [hmem.1, hhon, Bool.not_false, ↓reduceIte] at h0
        rw [h0]
        simp only [hstBA, whiskerLeft_prepQFor_hon n m k ℓ t s hhon, HProg.eval_map,
          HProg.eval_draw, comp_sample_hom, case_sample]
      dsimp only [stepMM]
      rw [inject_eq_mm_atState, ← writeP_eq_atState, ← LinearMap.comp_apply, ← QSys.mm_comp]
      have hpush :
          ((E ⊗ AC.reg QSys Unit) ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
            (α_ E (AC.reg QSys Unit) (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            (E ◁ switchStep n m k ℓ t mode (bStartPort n m k ℓ t)) ≫
            (α_ E (AC.reg QSys Unit) (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv =
          ACLang.sample (Bits n × Bits n) fun ba =>
            ((E ⊗ AC.reg QSys Unit) ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
              (α_ E (AC.reg QSys Unit) (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom ≫
              (E ◁ stepBA ba) ≫
              (α_ E (AC.reg QSys Unit) (AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv := by
        rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, havg,
          sample_whiskerLeft, sample_comp_hom, comp_sample_hom]
        refine congrArg (ACLang.sample _) (funext fun ba => ?_)
        rw [MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]
      rw [hpush, QSys.mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ba _ => ?_
      rw [QSys.mm_comp, LinearMap.comp_apply, writeP_eq_atState, ← inject_eq_mm_atState]
      rw [stepMM_prep_measAB (X := SwitchState n m k ℓ t) (E := E) n m k ℓ t s
        (prepQFor n m k ℓ t s)
        (fun x θ π pa au θ' y kIdeal => finishSwitchState n m k ℓ t mode (s, ba) x θ π pa au θ' y kIdeal)
        (stepBA ba) (hstBA ba)
        (blk_posSemidef (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s hτ_psd)]
      rw [smul_comm, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun θ _ => ?_)
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun pa _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun au _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun θ' _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun kIdeal _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [blkHerm']
      simp only [hhon, ↓reduceIte]
      rw [show (invCard (Bits n × Bits n) : ℂ) = (((Fintype.card (Bits n × Bits n) : ℝ)⁻¹ : ℝ) : ℂ) by
        simp [invCard]]
      rw [← emitVacMat_smul]
      congr 1
      have hpost_smul : ∀ {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
          (c : ℝ) (ρ : HermitianMat (d₁ × d₂) ℂ) (K : Matrix d₁ d₁ ℂ),
          (postMeas (c • ρ) K).mat = (c : ℂ) • (postMeas ρ K).mat := fun {d₁ d₂} _ _ _ _ c ρ K => by
        rw [postMeas, postMeas, HermitianMat.traceLeft_mat, HermitianMat.conj_apply_mat,
          HermitianMat.traceLeft_mat, HermitianMat.conj_apply_mat]
        ext i j
        simp [Matrix.traceLeft, Matrix.smul_mul, Matrix.mul_smul, Finset.mul_sum]
      have h1 : postMeas (((Fintype.card (Bits n × Bits n) : ℝ)⁻¹) • toABEHerm n (hprep_psd s)) (bb84Kraus θ x) =
          ((Fintype.card (Bits n × Bits n) : ℝ)⁻¹) • postMeas (toABEHerm n (hprep_psd s)) (bb84Kraus θ x) := by
        apply HermitianMat.ext; exact hpost_smul _ _ _
      rw [h1, hpost_smul]
    have hdiff :
        stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
          (switchStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ.mat -
        stepMM (P := (PostI n m k ℓ t).iface) (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
          (switchStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ.mat =
        ∑ p ∈ SA',
          (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
            Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
          ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
            ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
              let msg := aliceMsg x θ π pa au θ'
              let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
              (emitVacMat n (putOutSwitch n m k ℓ t p msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
                (postMeas (postMeas (blkHerm' p) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
               emitVacMat n (putOutSwitch n m k ℓ t p msg θ' pass (if pass then some kIdeal else none))
                (postMeas (postMeas (blkHerm' p) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
      conv_lhs => rw [hsplit]
      simp only [map_sum, ← Finset.sum_sub_distrib]
      have hpart := Finset.sum_filter_add_sum_filter_not SA (fun s => s.isHonest = true)
        (fun s => stepMM (P := (PostI n m k ℓ t).iface)
            (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
            (switchStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)) -
          stepMM (P := (PostI n m k ℓ t).iface)
            (S := AC.reg QSys (SwitchState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))
            (switchStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)))
      have hfiltF : SA.filter (fun s => ¬ s.isHonest = true) = SA.filter (fun s => s.isHonest = false) := by
        ext s; simp
      rw [← hpart, hfiltF, Finset.sum_union hdisjSA, Finset.sum_product, Finset.sum_product]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hmem := Finset.mem_filter.mp hs
        rw [hstep_hon .mid s hmem.1 hmem.2, hstep_hon .ideal s hmem.1 hmem.2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ba _ => ?_
        rw [← smul_sub]; congr 1
        simp only [← Finset.sum_sub_distrib, finishSwitchState]
        refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ =>
          Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun au _ =>
          Finset.sum_congr rfl fun θ' _ => Finset.sum_congr rfl fun kIdeal _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            cases (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 <;> rfl
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hmem := Finset.mem_filter.mp hs
        rw [hstep_adv .mid s hmem.1 hmem.2, hstep_adv .ideal s hmem.1 hmem.2, Finset.sum_singleton,
          ← smul_sub]
        congr 1
        simp only [← Finset.sum_sub_distrib, finishSwitchState]
        refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ =>
          Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun au _ =>
          Finset.sum_congr rfl fun θ' _ => Finset.sum_congr rfl fun kIdeal _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            cases (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 <;> rfl
    rw [hdiff]
    have hsec := half_traceNorm_sifted_emit_le n m k ℓ t hQI hSamp hν0 hν1 SA' blkHerm' hnn' hwA_le
      (putOutSwitch n m k ℓ t)
    have hsq_le : √(∑ p ∈ SA', (blkHerm' p).trace) ≤ 1 := by
      calc √(∑ p ∈ SA', (blkHerm' p).trace) ≤ √1 := Real.sqrt_le_sqrt hwA_le
        _ = 1 := Real.sqrt_one
    have hpe_nn : 0 ≤ epsPE m k ν := epsPE_nonneg m k ν
    nlinarith
  have hdist := dist_le_of_phase_switch
    (X := SwitchState n m k ℓ t) (Q := Qubits n ⊗ Qubits n)
    (P := (PostI n m k ℓ t).iface)
    (init := switchInitM n m k ℓ t)
    (step₁ := switchStep n m k ℓ t .mid)
    (step₂ := switchStep n m k ℓ t .ideal)
    (bStartPort n m k ℓ t) Switched Triggered hdisj
    hpin_init hpin_step₂ hagree_sw hstay_sw hagree_other henter₂ hswitch
    (W₁ := W₁) (W₂ := W₂) h1 h2 D
  have hobs1 : AC.obs (W₁.comp D) = (AC.attach D (MDISwitch n m k ℓ t .mid).res).obs := by
    rw [AC.obs_comp]; rfl
  have hobs2 : AC.obs (W₂.comp D) = (AC.attach D (MDISwitch n m k ℓ t .ideal).res).obs := by
    rw [AC.obs_comp]; rfl
  simpa only [AC.dist, hobs1, hobs2] using hdist

/-- **Stage S3**: every distinguisher on `PostIface n m k ℓ t` has advantage at most
`epsPA m ℓ t ν + 2 * epsPE m k ν` between `MDIRunBoth .mid` and `MDIRunBoth .ideal`. -/
theorem dist_run_mid_ideal
    (hQI : QIFacts) (hSamp : SamplingBound)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    |((AC.attach D ((MDIRunBoth .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs) -
     ((AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs)| ≤
      epsPA m ℓ t ν + 2 * epsPE m k ν := by
  have hmid := obs_both_eq_switch n m k ℓ t .mid D
  have hideal := obs_both_eq_switch n m k ℓ t .ideal D
  dsimp only [SwitchMode.toRunMode] at hmid hideal
  rw [hmid, hideal]
  let D' : AC.Distinguisher (PostI n m k ℓ t).iface :=
    (AC.Converter.relay (postRel n m k ℓ t)).comp D
  have hD : ∀ (R : AC.Resource (PostI n m k ℓ t).iface),
      (AC.attach D (R.restrict (postRel n m k ℓ t))).obs = (AC.attach D' R).obs := fun R =>
    ((AC.attachRelayIso (postRel n m k ℓ t) R).symm.under D).obs_eq.trans
      (AC.attachCompIso (AC.Converter.relay (postRel n m k ℓ t)) D R).symm.obs_eq
  rw [hD, hD]
  exact dist_switch_mid_ideal_raw n m k ℓ t hQI hSamp hν0 hν1 D'

end

end ACMDIQKD.PostSecrecy
