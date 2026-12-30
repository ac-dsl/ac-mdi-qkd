/-
# Stage S2: Correctness (`MDIRunBoth .real ≈[2^{-t}] MDIRunBoth .mid`)

Proves that every adaptive quantum distinguisher has advantage at most `2^{-t}` between
`MDIRunBoth .real` (where Bob outputs `bobFinish`'s key) and `MDIRunBoth .mid` (where Bob outputs
Alice's key `aliceKey` whenever `bobFinish` accepts), using `ACQKD.PostEngine`.
-/
import ACMDIQKD.Proofs.PostRun
import ACQKD.PostEngine

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
  ACQKD ACQKD.SiftSecrecy ACQKD.PostEngine ACMDIQKD.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder Classical

namespace ACMDIQKD.PostCorrect

noncomputable section

section Stage2

variable (n m k ℓ t : ℕ)

/-- Default dummy seed `au` held before `A.Get` in `MDIRunBoth_defer`. -/
def dummyAu : Seed m t := Classical.arbitrary (Seed m t)

/-- Initial program of `MDIRunBoth_defer`: does not draw `au`. -/
def runDeferInit :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n ⊗ Qubits n) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
  .map ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) <|
    .pure
      { x := zeroBits n, θ, π, pa, au := dummyAu m t, θ', y := zeroBits n, kIdeal,
        aliceSent := false, sentB := false, takenA := false, takenB := false,
        passArmed := false, announced := none, measured := false,
        baDelivered := false, answered := false, abDelivered := false,
        judged := false, vbDelivered := false }

/-- Step handler of `MDIRunBoth_defer`: draws `au` on the first `A.Get` when
`aliceSent && baDelivered && !answered`. -/
def runDeferHandle (mode : RunMode) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).A j × RunState n m k ℓ t)
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        if !s.answered then
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
            let s' := { s with au, answered := true }
            .pure (s'.aKey mode, s')
        else
          .pure (s.aKey mode, s)
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if !s.measured && !s.answered then
        if s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB) then
          .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
          .map (prepHonestQ n) <|
          .meas (Bits n) inferInstance (eprMeasAQ s.θ) fun x' =>
          .meas (Bits n) inferInstance (eprMeasBQ s.θ') fun y' =>
          .map (eprResetQ n) <|
            .pure ((),
              { s with
                x := x', y := y', sentB := true, takenA := true, takenB := true,
                announced := some ba, measured := true })
        else
          match s.announced with
          | none => .pure ((), { s with sentB := true })
          | some (b, a) =>
              .map (prepAdvQ n s.takenA s.takenB b a) <|
              .meas (Bits n) inferInstance (eprMeasAQ s.θ) fun x' =>
              .meas (Bits n) inferInstance (eprMeasBQ s.θ') fun y' =>
              .map (eprResetQ n) <|
                .pure ((), { s with x := x', y := y', sentB := true, measured := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if (s.measured && s.abDelivered) && s.answered then
        .pure (s.bKey mode, { s with judged := true })
      else
        .pure (none, s)
  | j, q, s => runBothHandle mode n m k ℓ t j q s

abbrev MDIRunBoth_defer (mode : RunMode) :
    HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := runDeferInit n m k ℓ t
  handle := runDeferHandle n m k ℓ t mode

/-- State map `MDIRunBoth_defer mode ⟶ MDIRunBoth mode`: samples `au` uniformly while `!s.answered`. -/
def mapDeferH (s : RunState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  if s.answered then writeP s (Qubits n ⊗ Qubits n)
  else ACLang.sample (Seed m t) fun au => writeP { s with au } (Qubits n ⊗ Qubits n)

private theorem runDefer_inv_init (mode : RunMode) :
    HProg.All (fun s => runInv s) (MDIRunBoth_defer n m k ℓ t mode).init := by
  dsimp only [MDIRunBoth_defer, runDeferInit]
  hprog_simp [runInv]; simp

private theorem runDefer_inv_step (mode : RunMode)
    (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j) (s : RunState n m k ℓ t)
    (hs : runInv s) :
    HProg.All (fun r => runInv r.2) ((MDIRunBoth_defer n m k ℓ t mode).handle j q s) := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  rcases j with (a | b) | (em | eab | eba | evb)
  · cases a
    · dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle]; hprog_simp [runInv]; simp_all
    · dsimp only [MDIRunBoth_defer, runDeferHandle]; split_ifs <;> (hprog_simp [runInv]; simp_all)
  · cases b
    · dsimp only [MDIRunBoth_defer, runDeferHandle]
      cases measured
      · cases answered
        · by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
          · simp only [Bool.not_false, Bool.and_true, hHon, ↓reduceIte]; hprog_simp [runInv]; simp_all
          · simp only [Bool.not_false, Bool.and_true, hHon, Bool.false_eq_true, ↓reduceIte]
            cases announced <;> (hprog_simp [runInv]; simp_all)
        · hprog_simp [runInv]; simp_all
      · hprog_simp [runInv]; simp_all
    · dsimp only [MDIRunBoth_defer, runDeferHandle]; split_ifs <;> (hprog_simp [runInv]; simp_all)
  · cases em <;> (dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle]; hprog_simp [runInv]; try split_ifs) <;> simp_all
  · cases eab <;> (dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all
  · cases eba <;> (dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all
  · cases evb <;> (dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all

set_option maxHeartbeats 800000 in
/-- Exact `0`-error simulation `MDIRunBoth_defer mode ⟶ MDIRunBoth mode`. -/
def deferSimHomOn (mode : RunMode) :
    AC.Resource.HomOn (MDIRunBoth_defer n m k ℓ t mode).res (MDIRunBoth mode n m k ℓ t).res :=
  HSystem.hom_of_inv_both (MDIRunBoth_defer n m k ℓ t mode) (MDIRunBoth mode n m k ℓ t)
    runInv
    { x := zeroBits n, θ := zeroBits n, π := Classical.ofNonempty,
      pa := Classical.ofNonempty, au := dummyAu m t, θ' := zeroBits n,
      y := zeroBits n, kIdeal := zeroBits ℓ,
      aliceSent := false, sentB := false, takenA := false, takenB := false,
      passArmed := false, announced := none, measured := false,
      baDelivered := false, answered := false, abDelivered := false,
      judged := false, vbDelivered := false }
    (by simp [runInv])
    (mapDeferH n m k ℓ t)
    (runDefer_inv_init n m k ℓ t mode)
    (by
      dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferInit, runInit, HSystem.initM]
      simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_pure, mapDeferH,
        Bool.false_eq_true, ↓reduceIte, comp_sample_hom]
      conv_lhs =>
        arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext θ'
        rw [ACMDIQKD.PostRun.sample_comm]
      conv_lhs =>
        arg 2; ext θ; arg 2; ext π; arg 2; ext pa
        rw [ACMDIQKD.PostRun.sample_comm])
    (fun j q s hs => ⟨runDefer_inv_step n m k ℓ t mode j q s hs, by
      let _ := (PostI n m k ℓ t).canQ j
      let _ := (PostI n m k ℓ t).canA j
      rcases hs with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases han : s.answered
      · have habF : s.abDelivered = false := by cases h : s.abDelivered; rfl; cases han.symm.trans (habAn h)
        have hjdF : s.judged = false := by cases h : s.judged; rfl; cases habF.symm.trans (hjdMAb h).2
        have hvbF : s.vbDelivered = false := by cases h : s.vbDelivered; rfl; cases hjdF.symm.trans (hvbJ h)
        have hrhs :
            (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapDeferH n m k ℓ t s) ≫
              (MDIRunBoth mode n m k ℓ t).stepM j =
            ACLang.sample (Seed m t) fun au =>
              ((MDIRunBoth mode n m k ℓ t).handle j q { s with au }).eval
                (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)) := by
          unfold mapDeferH
          rw [if_neg (by simp [han])]
          simp only [tensorHom_sample_right, sample_comp_hom]
          refine congrArg (ACLang.sample (Seed m t)) (funext fun au => ?_)
          exact (MDIRunBoth mode n m k ℓ t).step_written j q { s with au }
        rw [hrhs]
        rcases j with (a | b) | (em | eab | eba | evb)
        · cases a
          · simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
              HProg.eval_pure, mapDeferH, han, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right]
          · dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle]
            cases hreq : s.aliceSent <;> cases hba : s.baDelivered <;>
              simp only [han, hvbF, hreq, hba, Bool.not_false, Bool.and_true, Bool.and_false,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_draw, HProg.eval_pure,
                mapDeferH, RunState.aKey, tensorHom_sample_right]
        · cases b
          · dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle]
            cases hms : s.measured
            · by_cases hHon : s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB)
              · simp only [han, hHon, Bool.not_false, Bool.and_true, Bool.false_eq_true,
                  ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                  mapDeferH, tensorHom_sample_right, comp_sample_hom, case_sample]
                exact ACQuantum.Route.sample_comm _
              · simp only [han, hms, hHon, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
                cases hann : s.announced <;>
                  simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure, mapDeferH, han,
                    Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right, comp_sample_hom, case_sample]
            · simp only [han, hms, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                HProg.eval_pure, mapDeferH, tensorHom_sample_right]
          · simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle, habF,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferH, han,
              tensorHom_sample_right]
        · cases em <;> dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle] <;>
            split_ifs <;>
            simp only [HProg.eval_map, HProg.eval_pure, mapDeferH, han, Bool.false_eq_true,
              ↓reduceIte, tensorHom_sample_right, comp_sample_hom]
        · cases eab <;> simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
            han, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferH,
            tensorHom_sample_right]
        · cases eba <;> simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
            HProg.eval_pure, mapDeferH, han, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right]
        · cases evb <;> simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
            hjdF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapDeferH, han,
            tensorHom_sample_right]
      · simp only [mapDeferH, han, ↓reduceIte]
        rw [(MDIRunBoth mode n m k ℓ t).step_written j q s]
        rcases j with (a | b) | (em | eab | eba | evb)
        · cases a
          · simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
              HProg.eval_pure, mapDeferH, han, ↓reduceIte]
          · have hsn : { s with answered := true } = s := by
              generalize s = s0 at han ⊢; cases s0; simp_all
            dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle]
            simp only [han, hsn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp only [han, hsn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapDeferH]
        · cases b
          · have hms : s.measured = true := hbaM (hanAB han).2
            simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
              hms, han, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapDeferH]
          · dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle]
            simp only [han, Bool.and_true]
            split_ifs <;> simp only [HProg.eval_pure, mapDeferH, han, ↓reduceIte]
        · cases em <;> dsimp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle] <;>
            split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, mapDeferH, han, ↓reduceIte]
        · cases eab <;> simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
            HProg.eval_pure, mapDeferH, han, ↓reduceIte]
        · cases eba <;> simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
            HProg.eval_pure, mapDeferH, han, ↓reduceIte]
        · cases evb <;> simp only [MDIRunBoth_defer, MDIRunBoth, runDeferHandle, runBothHandle,
            HProg.eval_pure, mapDeferH, han, ↓reduceIte]⟩)

/-- Bad event: Alice answered, enough positions sifted, raw keys differ, yet tags collide. -/
def Bad (s : RunState n m k ℓ t) : Prop :=
  s.answered = true ∧
    ∃ p, sift m k s.θ s.θ' = some p ∧
      rawKey s.y p s.π ≠ rawKey s.x p s.π ∧
      hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)

/-- Supermartingale potential: `2^{-t}` before `A.Get` draws `au`, indicator of `Bad` after. -/
def V (s : RunState n m k ℓ t) : ℝ :=
  if s.answered then (if Bad n m k ℓ t s then 1 else 0) else (2 : ℝ) ^ (-(t : ℤ))

private theorem finish_snd_eq_aliceKey_of_not_bad (s : RunState n m k ℓ t)
    (han : s.answered = true) (hnb : ¬ Bad n m k ℓ t s) :
    s.finish.2 = if s.pass then aliceKey s.x s.θ s.π s.pa s.θ' else none := by
  cases hs : sift m k s.θ s.θ' with
  | none =>
    simp [RunState.finish, RunState.pass, RunState.msg, aliceMsg, bobFinish, hs]
  | some p =>
    dsimp only [RunState.finish, RunState.pass, RunState.msg, aliceMsg, aliceKey, bobFinish]
    simp only [hs, Option.map_some]
    by_cases hcond : testBits s.y p s.π = testBits s.x p s.π ∧
        hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)
    · have heq : rawKey s.y p s.π = rawKey s.x p s.π := by
        by_contra hne; exact hnb ⟨han, p, hs, hne, hcond.2⟩
      simp only [hcond.1, and_self, ↓reduceIte, heq]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

private theorem card_bad_au_le (s : RunState n m k ℓ t) :
    ((Finset.univ.filter fun au : Seed m t => Bad n m k ℓ t { s with au, answered := true }).card : ℝ) ≤
      (2 : ℝ) ^ (-(t : ℤ)) * (Fintype.card (Seed m t) : ℝ) := by
  cases hs : sift m k s.θ s.θ' with
  | none =>
    have hempty : (Finset.univ.filter fun au : Seed m t =>
        Bad n m k ℓ t { s with au, answered := true }) = ∅ := by ext au; simp [Bad, hs]
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  | some p =>
    by_cases hraw : rawKey s.y p s.π = rawKey s.x p s.π
    · have hempty : (Finset.univ.filter fun au : Seed m t =>
          Bad n m k ℓ t { s with au, answered := true }) = ∅ := by ext au; simp [Bad, hs, hraw]
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · have hfilt : (Finset.univ.filter fun au : Seed m t =>
          Bad n m k ℓ t { s with au, answered := true }) =
          Finset.univ.filter (fun au : Seed m t => hash au (rawKey s.y p s.π) = hash au (rawKey s.x p s.π)) := by
        ext au; simp [Bad, hs, hraw]
      rw [hfilt]
      exact card_hash_collision_le (rawKey s.x p s.π) (rawKey s.y p s.π) hraw

/-- Distinguisher advantage between `MDIRunBoth_defer .real` and `MDIRunBoth_defer .mid` is `≤ 2^{-t}`. -/
theorem dist_run_defer_real_mid (D : AC.Distinguisher (PostI n m k ℓ t).iface) :
    |((AC.attach D (MDIRunBoth_defer n m k ℓ t .real).res).obs) -
     ((AC.attach D (MDIRunBoth_defer n m k ℓ t .mid).res).obs)| ≤
      (2 : ℝ) ^ (-(t : ℤ)) := by
  refine dist_hsys_le_of_bad_switch (MDIRunBoth_defer n m k ℓ t .real) (MDIRunBoth_defer n m k ℓ t .mid)
    rfl rfl HEq.rfl HEq.rfl (Bad n m k ℓ t) (V n m k ℓ t) ((2 : ℝ) ^ (-(t : ℤ)))
    (fun s => by dsimp only [V]; split_ifs <;> positivity)
    (fun s hb => by simp [V, hb, hb.1])
    (fun j q s hnb => heq_of_eq <| by
      simp only [cast_eq]
      rcases j with (a | b) | (em | eab | eba | evb)
      · cases a
        · rfl
        · dsimp only [MDIRunBoth_defer, runDeferHandle]; split_ifs <;> rfl
      · cases b
        · rfl
        · dsimp only [MDIRunBoth_defer, runDeferHandle]
          split_ifs with h
          · simp only [RunState.bKey,
              finish_snd_eq_aliceKey_of_not_bad n m k ℓ t s ((Bool.and_eq_true _ _).mp h).2 hnb]
          · rfl
      · cases em <;> rfl
      · cases eab <;> rfl
      · cases eba <;> rfl
      · cases evb <;> rfl)
    (by
      dsimp only [MDIRunBoth_defer, runDeferInit]
      repeat refine HProg.ExpBound.draw_const fun _ => ?_
      simp [HProg.ExpBound, V])
    (fun j q s _ => by
      rcases j with (a | b) | (em | eab | eba | evb)
      · cases a
        · dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle, HProg.ExpBound,
            Function.comp_apply, V, Bad]
          exact le_rfl
        · dsimp only [MDIRunBoth_defer, runDeferHandle]
          split_ifs with h1 h2
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp h2
            refine ⟨fun au => if Bad n m k ℓ t { s with au, answered := true } then 1 else 0,
              fun au => by
                dsimp only [HProg.ExpBound, Function.comp_apply, V]
                simp only [↓reduceIte]
                split_ifs <;> exact le_rfl, ?_⟩
            simpa [V, hanF] using avg_bad_au_le _ (card_bad_au_le n m k ℓ t s)
          · exact le_rfl
          · exact le_rfl
      · cases b
        · dsimp only [MDIRunBoth_defer, runDeferHandle]
          split_ifs with h1 h2
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp h1).2
            refine HProg.ExpBound.draw_const fun _ => ?_
            intro x' y'; simp [HProg.ExpBound, V, hanF]
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp h1).2
            cases s.announced with
            | none => simp [HProg.ExpBound, V, hanF]
            | some ba => intro x' y'; simp [HProg.ExpBound, V, hanF]
          · exact le_rfl
        · dsimp only [MDIRunBoth_defer, runDeferHandle]
          split_ifs <;> dsimp only [HProg.ExpBound, Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases em <;> dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle] <;>
          split_ifs <;> dsimp only [HProg.ExpBound, Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases eab <;> dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle, HProg.ExpBound,
          Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases eba <;> dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle, HProg.ExpBound,
          Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases evb <;> dsimp only [MDIRunBoth_defer, runDeferHandle, runBothHandle, HProg.ExpBound,
          Function.comp_apply, V, Bad] <;> exact le_rfl)
    D

/-- **Stage S2**: Every distinguisher has advantage `≤ 2^{-t}` between `MDIRunBoth .real` and
`MDIRunBoth .mid`. -/
theorem dist_run_real_mid (D : AC.Distinguisher (PostI n m k ℓ t).iface) :
    |((AC.attach D (MDIRunBoth .real n m k ℓ t).res).obs) -
     ((AC.attach D (MDIRunBoth .mid n m k ℓ t).res).obs)| ≤
      (2 : ℝ) ^ (-(t : ℤ)) := by
  have hreal : (AC.attach D (MDIRunBoth .real n m k ℓ t).res).obs =
      (AC.attach D (MDIRunBoth_defer n m k ℓ t .real).res).obs :=
    ((deferSimHomOn n m k ℓ t .real).normalHom.under D).obs_eq.symm.trans
      ((deferSimHomOn n m k ℓ t .real).normalSelf.under D).obs_eq
  have hmid : (AC.attach D (MDIRunBoth .mid n m k ℓ t).res).obs =
      (AC.attach D (MDIRunBoth_defer n m k ℓ t .mid).res).obs :=
    ((deferSimHomOn n m k ℓ t .mid).normalHom.under D).obs_eq.symm.trans
      ((deferSimHomOn n m k ℓ t .mid).normalSelf.under D).obs_eq
  rw [hreal, hmid]
  exact dist_run_defer_real_mid n m k ℓ t D

end Stage2

end

end ACMDIQKD.PostCorrect
