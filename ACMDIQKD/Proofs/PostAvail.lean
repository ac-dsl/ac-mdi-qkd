/-
# Stage S4: Availability within `honestAbort n m k` (`post_available`)

Proves the availability half of `post_secure.statement` for MDI-QKD by reusing
`ACQKD.StdHsys.{AvailMid, dist_avail_mid, obs_avail_ideal, offsetEquiv, deliver1_equiv_relay,
deliver1BA_equiv_relay}`, `ACQuantum.Route.run_unit_single_ask`, and
`ACQuantum.BB84.eprN_meas_meas_case`:

1. **Relay collapse**: `forwardMDIM ≈ relay forwardMDIMRel` via `run_unit_single_ask`.
2. **Fusion onto `MDIRunBoth .real`**: `AvailReal` collapses the 4 benign flushes (`Pass`,
   `ab.Deliver`, `ba.Deliver`, `vb.Deliver`) into one `Flush`.
3. **Quantum-to-classical elimination (`AvailRealClDefer ⟶ AvailReal`, 0 error)**: uses
   `ACQuantum.BB84.eprN_meas_meas_case` at `B.Start` to replace `prepHonestQ` + `{Z, X}`
   measurements with classical sampling of `(x, r)` and `y i = if θ i == θ' i then x i else r i`.
4. **Purely classical bridges (`AvailRealClDefer ⟶ AvailRealCl` and `AvailMid false ⟶ AvailRealCl`,
   0 error)**: pulls `x` to `init` (and erases the unused `sentB` flag while `!measured`) and
   matches `ACQKD.StdHsys.AvailMid false` via `offsetEquiv`, `honest_keys_agree`, and
   `honest_abort_iff`.
5. **Assembly**: combines directly with `ACQKD.StdHsys.dist_avail_mid` and
   `ACQKD.StdHsys.obs_avail_ideal`.
-/
import ACMDIQKD.Proofs.PostRun
import ACQKD.StdHsys

open AcSpec ACLang ACStd ACQKD ACQKD.SiftSecrecy
  ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
open ACMDIQKD.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACMDIQKD.PostAvail

noncomputable section

local instance instDecEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

/-! ## Step 1: Collapse `forwardMDIM` to a stateless relay -/

section BlockerRelays

noncomputable def forwardMDIMRel (n : ℕ) : AC.Relabel (MDI_MEAS.E n).iface (forwardMDIM.out n).iface where
  f | .Flush => .Pass
  hIn | .Flush => rfl
  hOut | .Flush => rfl

theorem forwardMDIM_equiv_relay (n : ℕ) :
    AC.Converter.relay (forwardMDIMRel n) ≈ forwardMDIM n := by
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (forwardMDIMRel n)) (β := forwardMDIM n)
    (h := (forwardMDIM.hsys n).initM) (init := Category.id_comp _) (answer := fun R j => ?_)).equiv
  cases j
  have hInit : (forwardMDIM.hsys n).initM = writeP (C := QSys) () (𝟙_ QSys) := by
    simp only [HSystem.initM, forwardMDIM.hsys, forwardMDIM.init_eq, HProg.eval_pure]
  rw [hInit]
  dsimp only [forwardMDIM, HSystem.conv, HSystem.answer, forwardMDIM.hsys, AC.Converter.relay,
    forwardMDIMRel]
  rw [forwardMDIM.handle_out_Flush_eq]
  exact (run_unit_single_ask (I := MDI_MEAS.E n) .Pass rfl rfl rfl rfl _ _ _ _ R).symm

end BlockerRelays

/-! ## Step 2: `AvailReal` fused from `MDIRunBoth .real` -/

section RealFusion

variable (n m k ℓ t : ℕ)

def availRealHandle :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((AvailI ℓ).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((AvailI ℓ).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), q, s => runBothHandle .real n m k ℓ t (.inl (.inl .Start)) q s
  | .inl (.inl .Get), q, s => runBothHandle .real n m k ℓ t (.inl (.inl .Get)) q s
  | .inl (.inr .Start), q, s => runBothHandle .real n m k ℓ t (.inl (.inr .Start)) q s
  | .inl (.inr .Get), q, s => runBothHandle .real n m k ℓ t (.inl (.inr .Get)) q s
  | .inr releaseKey.out.Tag.Flush, _, s =>
      .pure ((), { s with
        passArmed := if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then true else s.passArmed,
        abDelivered := s.abDelivered || s.answered,
        baDelivered := s.baDelivered || s.measured,
        vbDelivered := s.vbDelivered || s.judged })

abbrev AvailReal : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := runInit n m k ℓ t
  handle := availRealHandle n m k ℓ t

abbrev postBetaR :=
  ((forwardMDIM n).par
    ((deliver1 (C := QSys) (AliceMsg n m k ℓ t)).par
      ((deliver1BA (C := QSys) (BobMsg n)).par (deliver1BA (C := QSys) Bool)))).comp
    (post_secure.zeta n m k ℓ t)

noncomputable def allFlushRel :
    AC.Relabel (EPostIface n m k ℓ t)
      ((forwardMDIM.out n).iface ⊕ᵢ
        ((deliver1.out (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
          ((deliver1BA.out (C := QSys) (BobMsg n)).iface ⊕ᵢ
            (deliver1BA.out (C := QSys) Bool).iface))) :=
  AC.Relabel.sum (forwardMDIMRel n)
    (AC.Relabel.sum (deliver1Rel (AliceMsg n m k ℓ t))
      (AC.Relabel.sum (deliver1BARel (BobMsg n)) (deliver1BARel Bool)))

theorem postBetaR_equiv :
    postBetaR n m k ℓ t ≈
      (AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t) := by
  have hpar_relay : ∀ {P₁ Q₁ P₂ Q₂ : AC.Interface QSys} (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂),
      AC.Converter.relay (m₁.sum m₂) ≈ (AC.Converter.relay m₁).par (AC.Converter.relay m₂) := by
    intro P₁ Q₁ P₂ Q₂ m₁ m₂
    refine AC.Converter.q_eq_q.mp ?_
    rw [AC.Converter.q_par, MonoidalCategory.tensorHom_def, AC.q_parL_relay, AC.q_parR_relay, AC.q_relay_comp]
    exact AC.q_relay_congr fun j => by cases j <;> rfl
  have h1 : AC.Converter.relay (allFlushRel n m k ℓ t) ≈
      (AC.Converter.relay (forwardMDIMRel n)).par
        ((AC.Converter.relay (deliver1Rel (AliceMsg n m k ℓ t))).par
          ((AC.Converter.relay (deliver1BARel (BobMsg n))).par
            (AC.Converter.relay (deliver1BARel Bool)))) :=
    (hpar_relay _ _).trans
      ((AC.Converter.Equiv.refl _).par
        ((hpar_relay _ _).trans
          ((AC.Converter.Equiv.refl _).par (hpar_relay _ _))))
  have hpar : (AC.Converter.relay (forwardMDIMRel n)).par
        ((AC.Converter.relay (deliver1Rel (AliceMsg n m k ℓ t))).par
          ((AC.Converter.relay (deliver1BARel (BobMsg n))).par
            (AC.Converter.relay (deliver1BARel Bool)))) ≈
      (forwardMDIM n).par ((deliver1 (C := QSys) (AliceMsg n m k ℓ t)).par
        ((deliver1BA (C := QSys) (BobMsg n)).par (deliver1BA (C := QSys) Bool))) :=
    (forwardMDIM_equiv_relay n).par
      ((deliver1_equiv_relay (AliceMsg n m k ℓ t)).par
        ((deliver1BA_equiv_relay (BobMsg n)).par (deliver1BA_equiv_relay Bool)))
  exact (h1.trans hpar).symm.comp_left (post_secure.zeta n m k ℓ t)

private theorem run_four_flushes_eq_availReal :
    let R := (MDIRunBoth .real n m k ℓ t).res
    let S := R.State
    let passS : S ⟶ S :=
      (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫ R.step (.inr (.inl .Pass)) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let abS : S ⟶ S :=
      (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫ R.step (.inr (.inr (.inl .Deliver))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let baS : S ⟶ S :=
      (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫ R.step (.inr (.inr (.inr (.inl .Deliver)))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let vbS : S ⟶ S :=
      (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫ R.step (.inr (.inr (.inr (.inr .Deliver)))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    (regUnitIso.hom ▷ S) ≫ (λ_ S).hom ≫ passS ≫ abS ≫ baS ≫ vbS ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
      (AvailReal n m k ℓ t).stepM (.inr .Flush) := by
  intro R S passS abS baS vbS
  refine step_written_ext (C := QSys) (q := none) (Qubits n ⊗ Qubits n) _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
  · have hpin : pinQ (C := QSys) Unit none = 𝟙 (AC.reg QSys Unit) := by
      unfold pinQ pinReg readP packQIso
      rw [case_unit]
      simp only [Iso.symm_hom, Iso.symm_inv, writeP, Category.assoc]
      have h1 : (ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫
          (ρ_ (AC.reg QSys Unit)).hom = regUnitIso.hom ≫ regUnitIso.inv := by
        have hdisc : ∀ f g : AC.reg QSys Unit ⟶ 𝟙_ QSys, f = g := fun _ _ =>
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        calc _ = ((ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
              (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
              (λ_ (𝟙_ QSys)).hom) ≫
              ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom) := by
                simp only [Category.assoc]
          _ = regUnitIso.hom ≫ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom) := by
                rw [hdisc ((ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
                  (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
                  (λ_ (𝟙_ QSys)).hom) regUnitIso.hom]
          _ = regUnitIso.hom ≫ regUnitIso.inv := by
                congr 1
                have h2 : (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom =
                    AC.Register.point () := by
                  rw [rightUnitor_naturality, ← MonoidalCategory.unitors_equal]; simp
                exact h2
      rw [h1, regUnitIso.hom_inv_id]
    rw [hpin, id_whiskerRight, Category.id_comp]
  · exact (AvailReal n m k ℓ t).pin_in_step (.inr .Flush)
  · dsimp only [packQ]
    have hp : pinReg (RunState n m k ℓ t) (Qubits n ⊗ Qubits n) ≫ passS = passS := by
      dsimp only [passS, S, R, HSystem.res]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        reassoc_of% ((MDIRunBoth .real n m k ℓ t).pin_step (.inr (.inl .Pass)))]
    have hcomp : ((AC.reg QSys Unit ◁ pinReg (RunState n m k ℓ t) (Qubits n ⊗ Qubits n)) ≫
        (regUnitIso.hom ▷ S)) = (regUnitIso.hom ▷ S) ≫ (𝟙_ QSys ◁ pinReg _ _) := by
      rw [whisker_exchange]
    rw [reassoc_of% hcomp, leftUnitor_naturality_assoc, reassoc_of% hp]
  · exact (AvailReal n m k ℓ t).pin_step (.inr .Flush)
  · cases q
    rw [(AvailReal n m k ℓ t).step_written (.inr .Flush) () s]
    have hstep1 : ∀ (step : AC.reg QSys Unit ⊗ S ⟶ AC.reg QSys Unit ⊗ S)
        (s₀ : RunState n m k ℓ t) (s₁ : RunState n m k ℓ t),
        (writeQ (C := QSys) () none ⊗ₘ writeP s₀ (Qubits n ⊗ Qubits n)) ≫ step =
          (writeQ (C := QSys) () none ⊗ₘ writeP s₁ (Qubits n ⊗ Qubits n)) →
        writeP s₀ (Qubits n ⊗ Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
          step ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom =
          writeP s₁ (Qubits n ⊗ Qubits n) := by
      intro step s₀ s₁ heq
      have hl : writeP s₀ (Qubits n ⊗ Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
          (λ_ (Qubits n ⊗ Qubits n)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₀ (Qubits n ⊗ Qubits n)) := by
        dsimp only [S, R, HSystem.res]
        simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
      rw [reassoc_of% hl, reassoc_of% heq]
      simp only [writeQ_none, MonoidalCategory.tensorHom_def, Category.assoc]
      have hr : (AC.Register.point () ▷ (Qubits n ⊗ Qubits n)) ≫
          (AC.reg QSys Unit ◁ writeP s₁ (Qubits n ⊗ Qubits n)) ≫
          (regUnitIso.hom ▷ S) ≫ (λ_ S).hom =
          (λ_ (Qubits n ⊗ Qubits n)).hom ≫ writeP s₁ (Qubits n ⊗ Qubits n) := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
        change (𝟙_ QSys ◁ writeP s₁ (Qubits n ⊗ Qubits n)) ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ S) ≫
          (λ_ S).hom = _
        rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, leftUnitor_naturality]
      dsimp only [packQ]
      rw [hr, Iso.inv_hom_id_assoc]
    have hpass : writeP s (Qubits n ⊗ Qubits n) ≫ passS =
        writeP { s with
          passArmed := if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then true else s.passArmed }
          (Qubits n ⊗ Qubits n) := by
      have h := (MDIRunBoth .real n m k ℓ t).step_written (.inr (.inl .Pass)) () s
      dsimp only [MDIRunBoth, runBothHandle] at h
      split_ifs with hc
      · simp only [hc, ↓reduceIte, HProg.eval_pure] at h
        exact hstep1 (R.step (.inr (.inl .Pass))) s _ h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure] at h
        exact hstep1 (R.step (.inr (.inl .Pass))) s _ h
    have hab : ∀ s₀, writeP s₀ (Qubits n ⊗ Qubits n) ≫ abS =
        writeP { s₀ with abDelivered := s₀.abDelivered || s₀.answered } (Qubits n ⊗ Qubits n) := fun s₀ => by
      have h := (MDIRunBoth .real n m k ℓ t).step_written (.inr (.inr (.inl .Deliver))) () s₀
      dsimp only [MDIRunBoth, runBothHandle] at h; simp only [HProg.eval_pure] at h
      exact hstep1 (R.step (.inr (.inr (.inl .Deliver)))) s₀ _ h
    have hba : ∀ s₀, writeP s₀ (Qubits n ⊗ Qubits n) ≫ baS =
        writeP { s₀ with baDelivered := s₀.baDelivered || s₀.measured } (Qubits n ⊗ Qubits n) := fun s₀ => by
      have h := (MDIRunBoth .real n m k ℓ t).step_written (.inr (.inr (.inr (.inl .Deliver)))) () s₀
      dsimp only [MDIRunBoth, runBothHandle] at h; simp only [HProg.eval_pure] at h
      exact hstep1 (R.step (.inr (.inr (.inr (.inl .Deliver))))) s₀ _ h
    have hvb : ∀ s₀, writeP s₀ (Qubits n ⊗ Qubits n) ≫ vbS =
        writeP { s₀ with vbDelivered := s₀.vbDelivered || s₀.judged } (Qubits n ⊗ Qubits n) := fun s₀ => by
      have h := (MDIRunBoth .real n m k ℓ t).step_written (.inr (.inr (.inr (.inr .Deliver)))) () s₀
      dsimp only [MDIRunBoth, runBothHandle] at h; simp only [HProg.eval_pure] at h
      exact hstep1 (R.step (.inr (.inr (.inr (.inr .Deliver))))) s₀ _ h
    have hpreW : (writeQ (C := QSys) () none ⊗ₘ writeP s (Qubits n ⊗ Qubits n)) ≫
        (regUnitIso.hom ▷ S) ≫ (λ_ S).hom = (λ_ (Qubits n ⊗ Qubits n)).hom ≫ writeP s (Qubits n ⊗ Qubits n) := by
      dsimp only [S, R, HSystem.res]
      simp only [writeQ_none, MonoidalCategory.tensorHom_def, Category.assoc]
      rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
      change (𝟙_ QSys ◁ writeP s (Qubits n ⊗ Qubits n)) ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ S) ≫
        (λ_ _).hom = _
      rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, leftUnitor_naturality]
    have hpostW : ∀ s₁, writeP s₁ (Qubits n ⊗ Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
        (λ_ (Qubits n ⊗ Qubits n)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₁ (Qubits n ⊗ Qubits n)) := fun s₁ => by
      dsimp only [S, R, HSystem.res]
      simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
    simp only
    rw [reassoc_of% hpreW, reassoc_of% hpass, reassoc_of% (hab _), reassoc_of% (hba _),
      reassoc_of% (hvb _), hpostW, Iso.hom_inv_id_assoc]
    dsimp only [AvailReal, availRealHandle]
    simp only [HProg.eval_pure]

private theorem point_cast_unit {X : Type} [CanHold QSys X] (hX : X = Unit) :
    AC.Register.point (C := QSys) (cast hX.symm ()) =
      AC.Register.point (C := QSys) () ≫ eqToHom (reg_eq_of_eq hX.symm) := by
  subst hX; simp

private theorem run_eff_ask_unit {I : CIface QSys} (R : AC.Resource I.iface)
    (i : I.Port) (hQ : I.Q i = Unit) (hA : I.A i = Unit)
    {α : Type} (c : I.A i → ACLang.Eff I α) {B : QSys}
    (k : α → AC.Prog I.iface (𝟙_ QSys) B) :
    letI := I.canQ i
    letI := I.canA i
    AC.run R ((ACLang.Eff.ask i (cast hQ.symm ()) c).toProg (Γ := []) k) =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫ R.step i ≫
        (eqToHom (reg_eq_of_eq hA) ▷ R.State) ≫
        (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv ≫
        AC.run R ((c (cast hA.symm ())).toProg (Γ := []) k) := by
  let _ := I.canQ i; let _ := I.canA i
  simp only [ACLang.Eff.toProg, ACLang.callAt, ACLang.caseAt, ACLang.intro, ACLang.split,
    ACLang.join, ACLang.appendIso, ACLang.ctx, Iso.symm_symm_eq, Iso.symm_hom, Iso.symm_inv,
    AC.run_precomp, AC.run, case_eq_unit hA, Category.assoc]
  have hpre :
      (((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫
        (AC.Register.point (cast hQ.symm ()) ▷ 𝟙_ QSys))) ≫ (λ_ _).hom) ▷ R.State) ≫
      ((β_ (I.iface.In i) (𝟙_ QSys)).hom ▷ R.State) ≫
      (α_ (𝟙_ QSys) (I.iface.In i) R.State).hom =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫
        (λ_ (I.iface.In i ⊗ R.State)).inv := by
    rw [point_cast_unit hQ]
    have h1 : ∀ (X : QSys) (p : 𝟙_ QSys ⟶ X),
        ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (p ▷ 𝟙_ QSys))) ≫
          (λ_ (X ⊗ 𝟙_ QSys)).hom ≫ (β_ X (𝟙_ QSys)).hom) ▷ R.State ≫
          (α_ (𝟙_ QSys) X R.State).hom =
        (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (p ▷ R.State) ≫ (λ_ (X ⊗ R.State)).inv := by
      intro X p
      have hp : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (p ▷ 𝟙_ QSys))) ≫
          (λ_ (X ⊗ 𝟙_ QSys)).hom ≫ (β_ X (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ p) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality_assoc,
          BraidedCategory.braiding_naturality_left]
        have hβ : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv) ≫
            (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom ≫ (β_ (𝟙_ QSys) (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).inv := by
          rw [braiding_tensorUnit_right]; monoidal
        rw [reassoc_of% hβ]
      rw [hp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, associator_naturality_middle]
      have hl : (λ_ (𝟙_ QSys)).inv ▷ R.State ≫ (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).hom =
          (λ_ (𝟙_ QSys ⊗ R.State)).inv := by monoidal
      rw [reassoc_of% hl, ← leftUnitor_inv_naturality]
    have h1' := h1 (I.iface.In i) (AC.Register.point () ≫ eqToHom (reg_eq_of_eq hQ.symm))
    simp only [comp_whiskerRight, Category.assoc] at h1' ⊢
    exact h1'
  have hpost :
      (α_ (𝟙_ QSys) (I.iface.Out i) R.State).inv ≫
      ((β_ (𝟙_ QSys) (I.iface.Out i)).hom ▷ R.State) ≫
      ((λ_ (I.iface.Out i ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
      (α_ (𝟙_ QSys) (I.iface.Out i ⊗ 𝟙_ QSys) R.State).hom ≫
      (𝟙_ QSys ◁ (α_ (I.iface.Out i) (𝟙_ QSys) R.State).hom) ≫
      (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hA) ≫ regUnitIso.hom) ▷ (𝟙_ QSys ⊗ R.State)) ≫
        (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
      (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ R.State) =
      (λ_ (I.iface.Out i ⊗ R.State)).hom ≫
        (eqToHom (reg_eq_of_eq hA) ▷ R.State) ≫
        (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv := by
    have h2 : ∀ (X : QSys) (d : X ⟶ 𝟙_ QSys),
        (α_ (𝟙_ QSys) X R.State).inv ≫
        ((β_ (𝟙_ QSys) X).hom ▷ R.State) ≫
        ((λ_ (X ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
        (α_ (𝟙_ QSys) (X ⊗ 𝟙_ QSys) R.State).hom ≫
        (𝟙_ QSys ◁ (α_ X (𝟙_ QSys) R.State).hom) ≫
        (𝟙_ QSys ◁ ((d ▷ (𝟙_ QSys ⊗ R.State)) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ R.State) =
        (λ_ (X ⊗ R.State)).hom ≫ (d ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv := by
      intro X d
      rw [MonoidalCategory.whiskerLeft_comp (𝟙_ QSys) (d ▷ (𝟙_ QSys ⊗ R.State)), Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_left,
        MonoidalCategory.whiskerLeft_comp_assoc]
      have hpull : (α_ (𝟙_ QSys) (X ⊗ 𝟙_ QSys) R.State).hom ≫
          (𝟙_ QSys ◁ (d ▷ 𝟙_ QSys ▷ R.State)) =
          ((𝟙_ QSys ◁ (d ▷ 𝟙_ QSys)) ▷ R.State) ≫ (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) R.State).hom := by
        rw [associator_naturality_middle]
      rw [reassoc_of% hpull]
      have hpull2 : ((β_ (𝟙_ QSys) X).hom ▷ R.State) ≫ ((λ_ (X ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
          ((𝟙_ QSys ◁ (d ▷ 𝟙_ QSys)) ▷ R.State) =
          (((𝟙_ QSys ◁ d) ≫ (β_ (𝟙_ QSys) (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).inv) ▷ R.State) := by
        simp only [← comp_whiskerRight]; congr 1
        rw [← leftUnitor_inv_naturality, ← BraidedCategory.braiding_naturality_right_assoc]
      rw [reassoc_of% hpull2, comp_whiskerRight_assoc]
      have hleft : (α_ (𝟙_ QSys) X R.State).inv ≫ ((𝟙_ QSys ◁ d) ▷ R.State) =
          (λ_ (X ⊗ R.State)).hom ≫ (d ▷ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).inv ≫
            (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv := by
        rw [← associator_inv_naturality_middle, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hleft]
      congr 1; congr 1
      simp only [braiding_tensorUnit_left, comp_whiskerRight, Category.assoc]; monoidal
    have h2' := h2 (I.iface.Out i) (eqToHom (reg_eq_of_eq hA) ≫ regUnitIso.hom)
    simp only [comp_whiskerRight, Category.assoc] at h2' ⊢
    exact h2'
  rw [reassoc_of% hpre, ← leftUnitor_inv_naturality_assoc, reassoc_of% hpost, Iso.inv_hom_id_assoc]

private theorem run_eff_ask_unit' {I : CIface QSys} (R : AC.Resource I.iface)
    (i : I.Port) (hQ : I.Q i = Unit) (hA : I.A i = Unit)
    {α : Type} (c : I.A i → ACLang.Eff I α) {B : QSys}
    (k : α → AC.Prog I.iface (𝟙_ QSys) B)
    (f : AC.reg QSys Unit ⊗ R.State ⟶ AC.reg QSys Unit ⊗ R.State)
    (hf : (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫ R.step i ≫
      (eqToHom (reg_eq_of_eq hA) ▷ R.State) = f) :
    letI := I.canQ i
    letI := I.canA i
    AC.run R ((ACLang.Eff.ask i (cast hQ.symm ()) c).toProg (Γ := []) k) =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        f ≫ (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv ≫
        AC.run R ((c (cast hA.symm ())).toProg (Γ := []) k) := by
  let _ := I.canQ i; let _ := I.canA i
  rw [run_eff_ask_unit R i hQ hA c k, ← hf]
  simp only [Category.assoc]

def availRealHom :
    AC.Resource.Hom
      ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))
      (AC.attach
        (AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))
        ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))) where
  h := (λ_ _).inv ≫
    (((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)).init ▷ _)
  init := by
    simp only [AC.Resource.restrict, HSystem.res, AC.attach, AC.Converter.parR,
      AvailReal, MDIRunBoth, HSystem.initM]
    monoidal
  step j := by
    rcases j with h | f
    · have hst : (AvailReal n m k ℓ t).stepM (.inl h) = (MDIRunBoth .real n m k ℓ t).stepM (.inl h) := by
        rcases h with a | b
        · cases a <;> (unfold HSystem.stepM; rfl)
        · cases b <;> (unfold HSystem.stepM; rfl)
      have heq_step : ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t)).step (.inl h) =
          (AvailReal n m k ℓ t).stepM (.inl h) := by
        rcases h with a | b
        · cases a <;>
            (dsimp only [AC.Resource.restrict, HSystem.res, postRel, sumFlatRel,
              QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim,
              Function.comp, _root_.id];
             simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, hst])
        · cases b <;>
            (dsimp only [AC.Resource.restrict, HSystem.res, postRel, sumFlatRel,
              QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim,
              Function.comp, _root_.id];
             simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, hst])
      dsimp only [AC.attach, AC.Converter.parR]
      rw [AC.run_pass, heq_step]
      dsimp only [AC.Resource.restrict, HSystem.res, availRel, QIface.sumRelabel]
      set Cinit := ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)).init
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
      have hb : ∀ {A B S T : QSys} (f : A ⊗ S ⟶ B ⊗ S) (c : 𝟙_ QSys ⟶ T),
          (A ◁ ((λ_ S).inv ≫ (c ▷ S))) ≫ (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫
            (α_ T A S).hom ≫ (T ◁ f) ≫ (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
          f ≫ (B ◁ ((λ_ S).inv ≫ (c ▷ S))) := by
        intro A B S T f c
        have h1 : (A ◁ ((λ_ S).inv ≫ (c ▷ S))) ≫ (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫
            (α_ T A S).hom = (λ_ (A ⊗ S)).inv ≫ (c ▷ (A ⊗ S)) := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
            ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
            comp_whiskerRight_assoc, associator_naturality_left]
          have hc : (A ◁ (λ_ S).inv) ≫ (α_ A (𝟙_ QSys) S).inv ≫ ((β_ A (𝟙_ QSys)).hom ▷ S) ≫
              (α_ (𝟙_ QSys) A S).hom = (λ_ (A ⊗ S)).inv := by
            rw [braiding_tensorUnit_right, comp_whiskerRight_assoc]; monoidal
          rw [reassoc_of% hc]
        have h2 : (c ▷ (B ⊗ S)) ≫ (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
            (λ_ (B ⊗ S)).hom ≫ (B ◁ ((λ_ S).inv ≫ (c ▷ S))) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle]
          have hc : (α_ (𝟙_ QSys) B S).inv ≫ ((β_ B (𝟙_ QSys)).inv ▷ S) ≫ (α_ B (𝟙_ QSys) S).hom =
              (λ_ (B ⊗ S)).hom ≫ (B ◁ (λ_ S).inv) := by
            rw [braiding_inv_tensorUnit_right, comp_whiskerRight_assoc]; monoidal
          rw [reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp]
        rw [reassoc_of% h1, ← whisker_exchange_assoc, h2, ← leftUnitor_inv_naturality_assoc,
          Iso.inv_hom_id_assoc]
      exact (hb _ Cinit).symm
    · cases f
      have hR := run_four_flushes_eq_availReal n m k ℓ t
      have hL_step : ((AvailReal n m k ℓ t).res.restrict (availRel ℓ)).step (.inr .Flush) =
          (AvailReal n m k ℓ t).stepM (.inr .Flush) := by
        dsimp only [AC.Resource.restrict, HSystem.res, availRel, QIface.sumRelabel, _root_.id]
        simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
      have hparR : (AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))).answer
          (.inr .Flush) =
          (((AC.Converter.relay (allFlushRel n m k ℓ t)).comp
            (post_secure.zeta n m k ℓ t)).answer .Flush).embedR := rfl
      rw [hL_step, AC.attach_step, hparR, AC.run_embedR, AC.run_comp_answer]
      rw [post_secure.zeta.eq_def, AC.run_comp_answer]
      rw [AC.run_iso' (AC.attachRelayIso _ _), AC.run_iso' ((AC.attachRelayIso _ _).restrict _)]
      rw [post_secure.adapter.eq_def]
      dsimp only [ACLang.CIface.Handler.conv, ACLang.CIface.Handler.answer,
        ACLang.readVals, ACLang.writeVals, ACLang.Eff.query]
      simp only [AC.run_precomp, AC.run, case_unit, Bind.bind, Pure.pure,
        ACLang.Eff.bind, Category.assoc]
      have hcl : ∀ {P : AC.Interface QSys} [IsEmpty P.Port] (p : AC.Prog P (𝟙_ QSys) (𝟙_ QSys)),
          p.close = 𝟙 (𝟙_ QSys) := fun p =>
        (AC.Affine.discard_unique p.close).trans (AC.Affine.discard_unique _).symm
      rw [run_eff_ask_unit' _ _ rfl rfl _ _ ((MDIRunBoth .real n m k ℓ t).stepM (.inr (.inl .Pass)))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMDIMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((MDIRunBoth .real n m k ℓ t).stepM (.inr (.inr (.inl .Deliver))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMDIMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((MDIRunBoth .real n m k ℓ t).stepM (.inr (.inr (.inr (.inl .Deliver)))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMDIMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((MDIRunBoth .real n m k ℓ t).stepM (.inr (.inr (.inr (.inr .Deliver)))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMDIMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id])]
      rw [← hR]
      simp only [AC.Resource.Iso.restrict, AC.attachRelayIso,
        AC.attach, AC.Resource.restrictR, AC.Resource.restrict,
        HSystem.res, AC.Converter.relay, allFlushRel, forwardMDIMRel, deliver1Rel,
        deliver1BARel, postRel, ePostRel, sumFlatRel, QIface.sumRelabel, AC.Relabel.comp,
        AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim, Function.comp, _root_.id,
        ACLang.Eff.toProg, AC.run, hcl, packQ, MonoidalCategory.tensorHom_def,
        id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      monoidal

theorem obs_avail_real (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs ((((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
      (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))).comp D) =
      (AC.attach D ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))).obs := by
  have h1 :
      AC.obs ((((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
        (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))).comp D) =
      AC.obs (((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
        ((AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)).comp D)) := by
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp]
    exact (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)) D
      ((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).toRes).obs_eq.symm
  rw [h1, obs_real_eq_both n m k ℓ t]
  have h2 :
      (AC.attach ((AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)).comp D)
        ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach ((AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))).comp D)
        ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
    have heq : AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t) ≈
        AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)) :=
      AC.Converter.q_eq_q.mp (by
        simp only [AC.Converter.q_parR, AC.Converter.q_eq_q.mpr (postBetaR_equiv n m k ℓ t)])
    have hconv : ((resToConv ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).comp
        (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))) ≈
        ((resToConv ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).comp
          (AC.Converter.parR (KeyH ℓ).iface
            ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))) :=
      AC.Converter.Equiv.comp_right _ heq
    have hobs := AC.obs_congr (hconv.comp_left D)
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp] at hobs
    have ha1 := (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)) D
      ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
    have ha2 := (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface
      ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))) D
      ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
    exact ha1.trans (hobs.trans ha2.symm)
  rw [h2]
  have ha := (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface
      ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))) D
      ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
  exact ha.trans ((availRealHom n m k ℓ t).under D).obs_eq.symm

end RealFusion

/-! ## Step 3: Quantum-to-classical bridge (`AvailRealClDefer ⟶ AvailReal` via `eprN_meas_meas_case`) -/

section ClassicalElim

variable (n m k ℓ t : ℕ)

/-- Honest-execution reachability invariant on `RunState`. -/
def availInv (s : RunState n m k ℓ t) : Prop :=
  s.takenA = s.measured ∧
  s.takenB = s.measured ∧
  s.announced.isSome = s.measured ∧
  (s.measured = true → s.passArmed = true ∧ s.sentB = true) ∧
  (s.passArmed = true → s.aliceSent = true) ∧
  (s.baDelivered = true → s.measured = true) ∧
  (s.answered = true → s.aliceSent = true ∧ s.baDelivered = true) ∧
  (s.abDelivered = true → s.answered = true) ∧
  (s.judged = true → s.measured = true ∧ s.abDelivered = true) ∧
  (s.vbDelivered = true → s.judged = true)

private def defaultAvailState : RunState n m k ℓ t :=
  { x := zeroBits n, θ := zeroBits n, π := Classical.ofNonempty,
    pa := Classical.ofNonempty, au := Classical.ofNonempty, θ' := zeroBits n,
    y := zeroBits n, kIdeal := zeroBits ℓ,
    aliceSent := false, sentB := false, takenA := false, takenB := false,
    passArmed := false, announced := none, measured := false,
    baDelivered := false, answered := false, abDelivered := false,
    judged := false, vbDelivered := false }

/-- Purely classical honest system (`Q = 𝟙_ QSys`) drawing `(ba, x, r)` at `B.Start`. -/
def availClDeferInit :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (𝟙_ QSys) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
    .pure
      { x := zeroBits n, θ, π, pa, au, θ', y := zeroBits n, kIdeal,
        aliceSent := false, sentB := false, takenA := false, takenB := false,
        passArmed := false, announced := none, measured := false,
        baDelivered := false, answered := false, abDelivered := false,
        judged := false, vbDelivered := false }

def availClDeferHandle :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).qOutObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), _, s => .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then .pure (s.aKey .real, { s with answered := true })
      else .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.passArmed && !s.measured then
        .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
        .draw (Bits n) inferInstance inferInstance inferInstance fun x' =>
        .draw (Bits n) inferInstance inferInstance inferInstance fun r =>
          .pure ((), { s with
            x := x', y := fun i => if s.θ i == s.θ' i then x' i else r i,
            sentB := true, takenA := true, takenB := true,
            announced := some ba, measured := true })
      else if !s.measured then
        .pure ((), { s with sentB := true })
      else .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered then .pure (s.bKey .real, { s with judged := true })
      else .pure (none, s)
  | .inr releaseKey.out.Tag.Flush, _, s =>
      .pure ((), { s with
        passArmed := if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then true else s.passArmed,
        abDelivered := s.abDelivered || s.answered,
        baDelivered := s.baDelivered || s.measured,
        vbDelivered := s.vbDelivered || s.judged })

abbrev AvailRealClDefer : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := 𝟙_ QSys
  init := availClDeferInit n m k ℓ t
  handle := availClDeferHandle n m k ℓ t

/-- Lift `AvailRealClDefer` (`Q = 𝟙_ QSys`) to `AvailReal` (`Q = Qubits n ⊗ Qubits n`):
always prepares vacuum (since `prepHonestQ` prepares `eprN n` directly inside `B.Start`). -/
def mapClToReal (s : RunState n m k ℓ t) :
    𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) ≫ writeP s (Qubits n ⊗ Qubits n)

/-- Adapter connecting `eprN_meas_meas_case` to `eprMeasAQ` + `eprMeasBQ` + `eprResetQ`. -/
private theorem eprN_eprMeasAB_case {D : QSys} (θ θ' : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ D)) :
    (𝟙_ QSys ◁ eprN n) ≫
      AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := Qubits n)
        (eprMeasAQ θ)
        (fun x =>
          AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            (eprMeasBQ θ')
            (fun y => eprResetQ n ≫ k x y)) =
    (λ_ (𝟙_ QSys)).hom ≫
      ACLang.sample (C := QSys) (Bits n) fun x =>
        ACLang.sample (C := QSys) (Bits n) fun r =>
          (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n))) ≫
            k x (fun i => if θ i == θ' i then x i else r i) := by
  have hbase := eprN_meas_meas_case θ θ'
    (k := fun x y => (λ_ (𝟙_ QSys)).inv ≫
      (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n))) ≫ k x y)
  rw [← hbase]
  have h1 : (𝟙_ QSys ◁ eprN n) = (λ_ (𝟙_ QSys)).hom ≫ eprN n ≫ (λ_ (Qubits n ⊗ Qubits n)).inv := by
    rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h1]
  simp only [Category.assoc]
  congr 1; congr 1
  rw [AC.Register.comp_case]
  refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (Qubits n)) ?_ ?_
  · dsimp only [eprMeasAQ]; monoidal
  · intro x
    simp only [tensorHom_id, id_whiskerRight, Category.id_comp, AC.Register.comp_case]
    refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
    · dsimp only [eprMeasBQ]; monoidal
    · intro y
      dsimp only [eprResetQ]
      simp only [tensorHom_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]

private theorem vac_prepHonestQ :
    (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n))) ≫ prepHonestQ n =
      𝟙_ QSys ◁ eprN n := by
  dsimp only [prepHonestQ]
  rw [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
    (AC.Affine.discard_unique (((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) ≫
      AC.Affine.discard (Qubits n ⊗ Qubits n))).trans
      (AC.Affine.discard_unique (𝟙 (𝟙_ QSys))).symm,
    Category.id_comp]

private theorem availInv_step_clDefer (j : (AvailI ℓ).Port) (q : (AvailI ℓ).Q j)
    (s : RunState n m k ℓ t) (hs : availInv n m k ℓ t s) :
    HProg.All (fun res => availInv n m k ℓ t res.2) (availClDeferHandle n m k ℓ t j q s) := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, sB, tA, tB, pA, an, ms, baD, anW, abD, jd, vbD⟩
  dsimp only [availInv] at hs
  rcases hs with ⟨htA, htB, han, hms, hpA, hbaM, hanAB, habAn, hjdMAb, hvbJ⟩
  rcases j with (a | b) | f
  · cases a
    · dsimp only [availClDeferHandle]; hprog_simp [availInv]; simp_all
    · dsimp only [availClDeferHandle]; split_ifs <;> (hprog_simp [availInv]; simp_all)
  · cases b
    · dsimp only [availClDeferHandle]; split_ifs <;> (hprog_simp [availInv]; simp_all)
    · dsimp only [availClDeferHandle]; split_ifs <;> (hprog_simp [availInv]; simp_all)
  · cases f
    dsimp only [availClDeferHandle]; hprog_simp [availInv]
    by_cases h : aS && !tA && !pA && an.isNone
    · simp only [h, ↓reduceIte]
      have haS : aS = true := by cases aS; simp at h; rfl
      refine ⟨htA, htB, han, fun hm => ⟨trivial, (hms hm).2⟩, fun _ => haS,
        fun hba => by cases baD <;> simp_all,
        fun han' => ⟨(hanAB han').1, by simp [(hanAB han').2]⟩,
        fun hab => by cases abD <;> simp_all,
        fun hjd => ⟨(hjdMAb hjd).1, by simp [(hjdMAb hjd).2]⟩,
        fun hvb => by cases vbD <;> simp_all⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ⟨htA, htB, han, hms, hpA,
        fun hba => by cases baD <;> simp_all,
        fun han' => ⟨(hanAB han').1, by simp [(hanAB han').2]⟩,
        fun hab => by cases abD <;> simp_all,
        fun hjd => ⟨(hjdMAb hjd).1, by simp [(hjdMAb hjd).2]⟩,
        fun hvb => by cases vbD <;> simp_all⟩

def clDeferToRealHomOn :
    AC.Resource.HomOn (AvailRealClDefer n m k ℓ t).res (AvailReal n m k ℓ t).res :=
  HSystem.hom_of_inv_both (AvailRealClDefer n m k ℓ t) (AvailReal n m k ℓ t)
    (availInv n m k ℓ t) (defaultAvailState n m k ℓ t) (by simp [defaultAvailState, availInv])
    (mapClToReal n m k ℓ t)
    (by dsimp only [AvailRealClDefer, availClDeferInit]; hprog_simp [availInv]; simp)
    (by
      dsimp only [AvailRealClDefer, AvailReal, availClDeferInit, runInit, HSystem.initM]
      simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_pure, mapClToReal])
    (fun j q s hs => ⟨availInv_step_clDefer n m k ℓ t j q s hs, by
      let _ := (AvailI ℓ).canQ j; let _ := (AvailI ℓ).canA j
      have hrhs :
          (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapClToReal n m k ℓ t s) ≫ (AvailReal n m k ℓ t).stepM j =
          ((AvailI ℓ).qInObj j ◁ ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n))) ≫
            ((AvailReal n m k ℓ t).handle j q s).eval
              (fun r => writeQ r.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)) := by
        rw [mapClToReal, ← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom, Category.assoc,
          (AvailReal n m k ℓ t).step_written j q s, MonoidalCategory.id_tensorHom]
      rw [hrhs]
      rcases hs with ⟨htA, htB, han, hms, hpA, hbaM, hanAB, habAn, hjdMAb, hvbJ⟩
      rcases j with (a | b) | f
      · cases a
        · simp only [AvailRealClDefer, AvailReal, availClDeferHandle, availRealHandle, runBothHandle,
            HProg.eval_pure, mapClToReal]
          rw [← Category.id_comp (writeQ () _), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
          simp only [Category.id_comp]
        · dsimp only [AvailRealClDefer, AvailReal, availClDeferHandle, availRealHandle, runBothHandle]
          cases hcond : (s.aliceSent && s.baDelivered) <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapClToReal];
             rw [← Category.id_comp (writeQ _ _), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom];
             simp only [Category.id_comp])
      · cases b
        · -- `B.Start`: uses `eprN_eprMeasAB_case`!
          dsimp only [AvailRealClDefer, AvailReal, availClDeferHandle, availRealHandle, runBothHandle,
            AvailI, KeyH, KeyA, KeyB, KEY_ABORT.H, KEY_ABORT.A, KEY_ABORT.B,
            QIface.sum, QIface.ofCIface, QIface.qInObj, QIface.qOutObj, qObj]
          cases hmsv : s.measured
          · have htAF : s.takenA = false := htA.trans hmsv
            have htBF : s.takenB = false := htB.trans hmsv
            have hanN : s.announced = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (han.trans hmsv))
            cases hpv : s.passArmed
            · simp only [hpv, hmsv, hanN, htAF, htBF, Bool.not_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapClToReal]
              rw [← Category.id_comp (writeQ () none), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
              simp only [Category.id_comp]
            · simp only [hpv, hmsv, hanN, htAF, htBF, Bool.not_false, Bool.and_true, Bool.or_true,
                Option.isNone_none, ↓reduceIte, HProg.eval_draw, HProg.eval_meas, HProg.eval_map,
                HProg.eval_pure, mapClToReal]
              rw [comp_sample_hom]
              refine congrArg (ACLang.sample (Bits n × Bits n)) (funext fun ba => ?_)
              rw [← Category.assoc, vac_prepHonestQ n, eprN_eprMeasAB_case n s.θ s.θ']
              simp only [comp_sample_hom]
              refine congrArg (ACLang.sample (Bits n)) (funext fun x' =>
                congrArg (ACLang.sample (Bits n)) (funext fun r => ?_))
              rw [← Category.id_comp (writeQ () none), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
              simp only [Category.id_comp, Iso.hom_inv_id_assoc]
          · simp only [hmsv, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapClToReal]
            rw [← Category.id_comp (writeQ () none), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
            simp only [Category.id_comp]
        · dsimp only [AvailRealClDefer, AvailReal, availClDeferHandle, availRealHandle, runBothHandle,
            AvailI, KeyH, KeyA, KeyB, KEY_ABORT.H, KEY_ABORT.A, KEY_ABORT.B,
            QIface.sum, QIface.ofCIface, QIface.qInObj, QIface.qOutObj, qObj]
          cases hcond : (s.measured && s.abDelivered) <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapClToReal];
             rw [← Category.id_comp (writeQ _ none), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom];
             simp only [Category.id_comp])
      · cases f
        dsimp only [AvailRealClDefer, AvailReal, availClDeferHandle, availRealHandle,
          AvailI, QIface.sum, QIface.ofCIface, QIface.qInObj, QIface.qOutObj, qObj]
        simp only [HProg.eval_pure, mapClToReal]
        rw [← Category.id_comp (writeQ () none), ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
        simp only [Category.id_comp]⟩)

end ClassicalElim

/-! ## Step 4: Purely classical bridges `AvailRealClDefer ⟶ AvailRealCl` and `AvailMid false ⟶ AvailRealCl` -/

section ClassicalBridge

variable (n m k ℓ t : ℕ)

/-- Purely classical honest system (`Q = 𝟙_ QSys`) drawing `x` eagerly at `init` and `(ba, r)` at `B.Start`,
with `sentB = measured` (erasing the unused `sentB` flag prior to measurement). -/
def availClInit :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (𝟙_ QSys) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun x =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
    .pure
      { x, θ, π, pa, au, θ', y := zeroBits n, kIdeal,
        aliceSent := false, sentB := false, takenA := false, takenB := false,
        passArmed := false, announced := none, measured := false,
        baDelivered := false, answered := false, abDelivered := false,
        judged := false, vbDelivered := false }

def availClHandle :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).qOutObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), _, s => .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then .pure (s.aKey .real, { s with answered := true })
      else .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.passArmed && !s.measured then
        .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
        .draw (Bits n) inferInstance inferInstance inferInstance fun r =>
          .pure ((), { s with
            y := fun i => if s.θ i == s.θ' i then s.x i else r i,
            sentB := true, takenA := true, takenB := true,
            announced := some ba, measured := true })
      else .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered then .pure (s.bKey .real, { s with judged := true })
      else .pure (none, s)
  | .inr releaseKey.out.Tag.Flush, _, s =>
      .pure ((), { s with
        passArmed := if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then true else s.passArmed,
        abDelivered := s.abDelivered || s.answered,
        baDelivered := s.baDelivered || s.measured,
        vbDelivered := s.vbDelivered || s.judged })

abbrev AvailRealCl : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := 𝟙_ QSys
  init := availClInit n m k ℓ t
  handle := availClHandle n m k ℓ t

/-- State map `AvailRealClDefer ⟶ AvailRealCl`: samples `x` uniformly and normalizes `sentB := false`
while `!s.measured`. -/
def mapDeferX (s : RunState n m k ℓ t) :
    𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ 𝟙_ QSys :=
  if s.measured then writeP s (𝟙_ QSys)
  else ACLang.sample (Bits n) fun x => writeP { s with x, sentB := false } (𝟙_ QSys)

def clDeferToClHomOn :
    AC.Resource.HomOn (AvailRealClDefer n m k ℓ t).res (AvailRealCl n m k ℓ t).res :=
  HSystem.hom_of_inv_both (AvailRealClDefer n m k ℓ t) (AvailRealCl n m k ℓ t)
    (availInv n m k ℓ t) (defaultAvailState n m k ℓ t) (by simp [defaultAvailState, availInv])
    (mapDeferX n m k ℓ t)
    (by dsimp only [AvailRealClDefer, availClDeferInit]; hprog_simp [availInv]; simp)
    (by
      dsimp only [AvailRealClDefer, AvailRealCl, availClDeferInit, availClInit, HSystem.initM]
      simp only [HProg.eval_draw, HProg.eval_pure, mapDeferX, Bool.false_eq_true, ↓reduceIte]
      conv_lhs => arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; arg 2; ext θ'; rw [ACQuantum.Route.sample_comm]
      conv_lhs => arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; rw [ACQuantum.Route.sample_comm]
      conv_lhs => arg 2; ext θ; arg 2; ext π; arg 2; ext pa; rw [ACQuantum.Route.sample_comm]
      conv_lhs => arg 2; ext θ; arg 2; ext π; rw [ACQuantum.Route.sample_comm]
      conv_lhs => arg 2; ext θ; rw [ACQuantum.Route.sample_comm]
      rw [ACQuantum.Route.sample_comm])
    (fun j q s hs => ⟨availInv_step_clDefer n m k ℓ t j q s hs, by
      let _ := (AvailI ℓ).canQ j; let _ := (AvailI ℓ).canA j
      rcases hs with ⟨htA, htB, han, hmsInv, hpA, hbaM, hanAB, habAn, hjdMAb, hvbJ⟩
      cases hms : s.measured
      · have hbaF : s.baDelivered = false := by cases h : s.baDelivered; rfl; cases hms.symm.trans (hbaM h)
        have hrhs :
            (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapDeferX n m k ℓ t s) ≫ (AvailRealCl n m k ℓ t).stepM j =
            ACLang.sample (Bits n) fun x =>
              ((AvailRealCl n m k ℓ t).handle j q { s with x, sentB := false }).eval
                (fun r => writeQ r.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP r.2 (𝟙_ QSys)) := by
          unfold mapDeferX
          rw [if_neg (by simp [hms])]
          simp only [tensorHom_sample_right, sample_comp_hom]
          refine congrArg (ACLang.sample (Bits n)) (funext fun x => ?_)
          exact (AvailRealCl n m k ℓ t).step_written j q { s with x, sentB := false }
        rw [hrhs]
        rcases j with (a | b) | f
        · cases a
          · dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
            simp only [HProg.eval_pure, mapDeferX, hms, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right]
          · dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
            simp only [hbaF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapDeferX, hms, tensorHom_sample_right]
        · cases b
          · dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
            cases hpv : s.passArmed
            · simp only [hms, hpv, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                HProg.eval_pure, mapDeferX, tensorHom_sample_right]
            · simp only [hms, hpv, Bool.not_false, Bool.and_true, ↓reduceIte,
                HProg.eval_draw, HProg.eval_pure, mapDeferX]
              rw [ACQuantum.Route.sample_comm]
          · dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
            simp only [hms, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapDeferX, tensorHom_sample_right]
        · cases f
          dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
          simp only [HProg.eval_pure, mapDeferX, hms, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right]
      · simp only [mapDeferX, hms, ↓reduceIte]
        rw [(AvailRealCl n m k ℓ t).step_written j q s]
        rcases j with (a | b) | f
        · cases a
          · simp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle,
              HProg.eval_pure, mapDeferX, hms, ↓reduceIte]
          · dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
            split_ifs <;> simp only [HProg.eval_pure, mapDeferX, hms, ↓reduceIte]
        · cases b
          · simp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle,
              hms, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, mapDeferX]
          · dsimp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle]
            split_ifs <;> simp only [HProg.eval_pure, mapDeferX, hms, ↓reduceIte]
        · cases f
          simp only [AvailRealClDefer, AvailRealCl, availClDeferHandle, availClHandle,
            HProg.eval_pure, mapDeferX, hms, ↓reduceIte]⟩)

/-- Purely classical lifting map `AvailMid false ⟶ AvailRealCl` using `ACQKD.StdHsys.offsetEquiv`. -/
def mapMidToCl (s : AvailMidState n ℓ) :
    𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ 𝟙_ QSys :=
  ACLang.sample (Bits n) fun x =>
  ACLang.sample (TestSet m k) fun π =>
  ACLang.sample (Fin ℓ → Fin m → Bool) fun A =>
  ACLang.sample (Seed m t) fun au =>
  ACLang.sample (Bits ℓ) fun kIdeal =>
  ACLang.sample (Bits n × Bits n) fun ba =>
  ACLang.sample (Bits n) fun r =>
    let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ s.θ s.θ' x π A s.key)
    let y : Bits n := if s.bobMeasured then (fun i => if s.θ i == s.θ' i then x i else r i)
                      else zeroBits n
    let rs : RunState n m k ℓ t :=
      { x, θ := s.θ, π, pa, au, θ' := s.θ', y, kIdeal,
        aliceSent := s.aliceSent, sentB := s.bobMeasured,
        takenA := s.bobMeasured, takenB := s.bobMeasured,
        passArmed := s.arrived,
        announced := if s.bobMeasured then some ba else none,
        measured := s.bobMeasured,
        baDelivered := s.baDone, answered := s.answered, abDelivered := s.abDone,
        judged := s.judged, vbDelivered := s.vbDone }
    writeP rs (𝟙_ QSys)

private theorem sample_prod_eq {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (g : X × Y → (A ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => ACLang.sample (C := QSys) Y fun y => g (x, y)) =
      ACLang.sample (C := QSys) (X × Y) g := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum, smul_smul]
  have hinv : invCard X * invCard Y = invCard (X × Y) := by
    simp [invCard, Fintype.card_prod, _root_.mul_inv_rev, mul_comm]
  rw [hinv]; congr 1
  exact (Fintype.sum_prod_type (fun p => mm (g p) M)).symm

private theorem sample_init_reorder {Z : QSys}
    {TKey TΘ TΘ' TX TPi TA TAu TK : Type}
    [Fintype TKey] [Fintype TΘ] [Fintype TΘ'] [Fintype TX]
    [Fintype TPi] [Fintype TA] [Fintype TAu] [Fintype TK]
    [Nonempty TKey] [Nonempty TΘ] [Nonempty TΘ'] [Nonempty TX]
    [Nonempty TPi] [Nonempty TA] [Nonempty TAu] [Nonempty TK]
    (e : TΘ → TΘ' → TX → TPi → TA → (TKey ≃ TKey))
    (F : TX → TΘ → TΘ' → TPi → TA → TKey → TAu → TK → (𝟙_ QSys ⟶ Z)) :
    (ACLang.sample (C := QSys) TKey fun key =>
     ACLang.sample TΘ fun θ =>
     ACLang.sample TΘ' fun θ' =>
     ACLang.sample TX fun x =>
     ACLang.sample TPi fun π =>
     ACLang.sample TA fun A =>
     ACLang.sample TAu fun au =>
     ACLang.sample TK fun kIdeal =>
       F x θ θ' π A (e θ θ' x π A key) au kIdeal) =
    (ACLang.sample (C := QSys) TX fun x =>
     ACLang.sample TΘ fun θ =>
     ACLang.sample TPi fun π =>
     ACLang.sample TA fun A =>
     ACLang.sample TKey fun b =>
     ACLang.sample TAu fun au =>
     ACLang.sample TΘ' fun θ' =>
     ACLang.sample TK fun kIdeal =>
       F x θ θ' π A b au kIdeal) := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum, smul_smul]
  congr 1; · ring
  rw [Finset.sum_comm]
  have h1 : ∀ θ : TΘ,
      (∑ key : TKey, ∑ θ' : TΘ', ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ au : TAu, ∑ kIdeal : TK,
        mm (F x θ θ' π A (e θ θ' x π A key) au kIdeal) M) =
      ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ b : TKey, ∑ au : TAu, ∑ θ' : TΘ', ∑ kIdeal : TK,
        mm (F x θ θ' π A b au kIdeal) M := fun θ => by
    rw [Finset.sum_comm]
    have h2 : ∀ θ' : TΘ',
        (∑ key : TKey, ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ au : TAu, ∑ kIdeal : TK,
          mm (F x θ θ' π A (e θ θ' x π A key) au kIdeal) M) =
        ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ b : TKey, ∑ au : TAu, ∑ kIdeal : TK,
          mm (F x θ θ' π A b au kIdeal) M := fun θ' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      exact Fintype.sum_equiv (e θ θ' x π A) _ _ (fun _ => rfl)
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  simp_rw [h1]
  exact Finset.sum_comm

private theorem normAvailMid_idem' (s : AvailMidState n ℓ) :
    normAvailMid (normAvailMid s) = normAvailMid s := by
  dsimp only [normAvailMid]
  have h : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  simp only [h]

private theorem normAvailMid_step_aS' (s : AvailMidState n ℓ) :
    let sn := normAvailMid s
    normAvailMid { sn with aliceSent := true } = { sn with aliceSent := true } := by
  dsimp only [normAvailMid]
  have h : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  simp only [Bool.and_true, h]

private theorem normAvailMid_step_an' (s : AvailMidState n ℓ) (hba : (normAvailMid s).baDone = true) :
    let sn := normAvailMid s
    normAvailMid { sn with answered := true } = { sn with answered := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at hba ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_bm' (s : AvailMidState n ℓ) (har : (normAvailMid s).arrived = true) :
    let sn := normAvailMid s
    normAvailMid { sn with bobMeasured := true } = { sn with bobMeasured := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at har ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_jd' (s : AvailMidState n ℓ) (hab : (normAvailMid s).abDone = true) :
    let sn := normAvailMid s
    normAvailMid { sn with judged := true } = { sn with judged := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at hab ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_flush' (s : AvailMidState n ℓ) :
    let sn := normAvailMid s
    normAvailMid { sn with
      arrived := sn.arrived || sn.aliceSent,
      baDone := sn.baDone || sn.bobMeasured,
      abDone := sn.abDone || sn.answered,
      vbDone := sn.vbDone || sn.judged } =
    { sn with
      arrived := sn.arrived || sn.aliceSent,
      baDone := sn.baDone || sn.bobMeasured,
      abDone := sn.abDone || sn.answered,
      vbDone := sn.vbDone || sn.judged } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid]
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

/-- **Bridge 4a**: exact `0`-error classical simulation `AvailMid false ⟶ AvailRealCl`. -/
def availMidToClHomOn :
    AC.Resource.HomOn (AvailMid false n m k ℓ).res (AvailRealCl n m k ℓ t).res :=
  HSystem.homOn_of_ports (AvailMid false n m k ℓ) (AvailRealCl n m k ℓ t)
    normAvailMid (mapMidToCl n m k ℓ t)
    (by
      dsimp only [AvailMid, availMidInit, HSystem.initM]
      simp only [HProg.eval_draw, HProg.eval_pure, normAvailMid, Bool.and_false])
    (fun j q s => by
      dsimp only; let _ := (AvailI ℓ).canA j
      rcases j with (a | b) | f
      · cases a
        · simp only [AvailMid, availMidHandle, HProg.eval_pure, normAvailMid_step_aS']
        · dsimp only [AvailMid, availMidHandle]
          by_cases h : ((normAvailMid s).aliceSent && (normAvailMid s).baDone) = true
          · simp only [h, ↓reduceIte, HProg.eval_pure, normAvailMid_step_an' n ℓ s (Bool.and_eq_true _ _ |>.mp h).2]
          · have hF := Bool.eq_false_iff.mpr h
            simp only [hF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, normAvailMid_idem']
      · cases b
        · dsimp only [AvailMid, availMidHandle]
          by_cases h : ((normAvailMid s).arrived && !(normAvailMid s).bobMeasured) = true
          · simp only [h, ↓reduceIte, HProg.eval_pure, normAvailMid_step_bm' n ℓ s (Bool.and_eq_true _ _ |>.mp h).1]
          · have hF := Bool.eq_false_iff.mpr h
            simp only [hF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, normAvailMid_idem']
        · dsimp only [AvailMid, availMidHandle]
          by_cases h : ((normAvailMid s).bobMeasured && (normAvailMid s).abDone) = true
          · simp only [h, ↓reduceIte, HProg.eval_pure, normAvailMid_step_jd' n ℓ s (Bool.and_eq_true _ _ |>.mp h).2]
          · have hF := Bool.eq_false_iff.mpr h
            simp only [hF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, normAvailMid_idem']
      · cases f; simp only [AvailMid, availMidHandle, HProg.eval_pure, normAvailMid_step_flush'])
    (by
      dsimp only [AvailMid, AvailRealCl, availMidInit, availClInit, HSystem.initM]
      simp only [eval_draw_eq, HProg.eval_pure, mapMidToCl, Bool.false_eq_true, ↓reduceIte,
        ACQuantum.Route.sample_const]
      let F : Bits n → Bits n → Bits n → TestSet m k → (Fin ℓ → Fin m → Bool) → Bits ℓ → Seed m t → Bits ℓ →
          (𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ 𝟙_ QSys) :=
        fun x θ θ' π A b au kIdeal =>
          writeP (X := RunState n m k ℓ t)
            { x, θ, π, au, θ', kIdeal, pa := (A, b), y := zeroBits n,
              aliceSent := false, sentB := false, takenA := false, takenB := false,
              passArmed := false, announced := none, measured := false,
              baDelivered := false, answered := false, abDelivered := false,
              judged := false, vbDelivered := false } (𝟙_ QSys)
      have hpa : ∀ (x θ : Bits n) (π : TestSet m k),
          (ACLang.sample (C := QSys) (Seed m ℓ) fun pa =>
           ACLang.sample (Seed m t) fun au =>
           ACLang.sample (Bits n) fun θ' =>
           ACLang.sample (Bits ℓ) fun kIdeal => F x θ θ' π pa.1 pa.2 au kIdeal) =
          (ACLang.sample (C := QSys) (Fin ℓ → Fin m → Bool) fun A =>
           ACLang.sample (Bits ℓ) fun b =>
           ACLang.sample (Seed m t) fun au =>
           ACLang.sample (Bits n) fun θ' =>
           ACLang.sample (Bits ℓ) fun kIdeal => F x θ θ' π A b au kIdeal) :=
        fun x θ π => (sample_prod_eq (X := Fin ℓ → Fin m → Bool) (Y := Bits ℓ) _).symm
      refine (sample_init_reorder (offsetEquiv n m k ℓ) F).trans ?_
      refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
        congrArg (ACLang.sample (Bits n)) (funext fun θ =>
        congrArg (ACLang.sample (TestSet m k)) (funext fun π => (hpa x θ π).symm))))
    (fun j q s => by
      let _ := (AvailI ℓ).canQ j; let _ := (AvailI ℓ).canA j
      set sn := normAvailMid s
      have hrhs :
          (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapMidToCl n m k ℓ t sn) ≫ (AvailRealCl n m k ℓ t).stepM j =
          ACLang.sample (Bits n) fun x =>
          ACLang.sample (TestSet m k) fun π =>
          ACLang.sample (Fin ℓ → Fin m → Bool) fun A =>
          ACLang.sample (Seed m t) fun au =>
          ACLang.sample (Bits ℓ) fun kIdeal =>
          ACLang.sample (Bits n × Bits n) fun ba =>
          ACLang.sample (Bits n) fun r =>
            let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key)
            let y : Bits n := if sn.bobMeasured then (fun i => if sn.θ i == sn.θ' i then x i else r i)
                              else zeroBits n
            ((AvailRealCl n m k ℓ t).handle j q
              { x, θ := sn.θ, π, pa, au, θ' := sn.θ', y, kIdeal,
                aliceSent := sn.aliceSent, sentB := sn.bobMeasured,
                takenA := sn.bobMeasured, takenB := sn.bobMeasured,
                passArmed := sn.arrived,
                announced := if sn.bobMeasured then some ba else none,
                measured := sn.bobMeasured,
                baDelivered := sn.baDone, answered := sn.answered, abDelivered := sn.abDone,
                judged := sn.judged, vbDelivered := sn.vbDone }).eval
              (fun res => writeQ res.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP res.2 (𝟙_ QSys)) := by
        simp only [mapMidToCl, tensorHom_sample_right, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun x =>
          congrArg (ACLang.sample _) (funext fun π =>
          congrArg (ACLang.sample _) (funext fun A =>
          congrArg (ACLang.sample _) (funext fun au =>
          congrArg (ACLang.sample _) (funext fun kIdeal =>
          congrArg (ACLang.sample _) (funext fun ba =>
          congrArg (ACLang.sample _) (funext fun r => ?_)))))))
        exact (AvailRealCl n m k ℓ t).step_written j q _
      rw [hrhs]
      have hhonest : ∀ (x r : Bits n), Honest x (fun i => if sn.θ i == sn.θ' i then x i else r i) sn.θ sn.θ' :=
        fun x r i hi => by simp [hi]
      have hvb_bm : sn.vbDone = true → sn.bobMeasured = true := by
        dsimp only [sn, normAvailMid]; intro h
        have hjd := (Bool.and_eq_true _ _).mp h |>.2
        have hab := (Bool.and_eq_true _ _).mp hjd |>.2
        have han := (Bool.and_eq_true _ _).mp hab |>.2
        have hba := (Bool.and_eq_true _ _).mp han |>.2
        exact (Bool.and_eq_true _ _).mp hba |>.2
      have hbm_arr : sn.bobMeasured = true → sn.arrived = true := by
        dsimp only [sn, normAvailMid]; intro h
        exact (Bool.and_eq_true _ _).mp h |>.2
      rcases j with (a | b) | f
      · cases a
        · simp only [AvailMid, AvailRealCl, availMidHandle, availClHandle, HProg.eval_pure,
            mapMidToCl, tensorHom_sample_right]
        · dsimp only [AvailMid, AvailRealCl, availMidHandle, availClHandle]
          by_cases hc : (sn.aliceSent && sn.baDone) = true
          · simp only [hc, ↓reduceIte, HProg.eval_pure, mapMidToCl, tensorHom_sample_right]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun ba =>
              congrArg (ACLang.sample _) (funext fun r => ?_)))))))
            cases hvb : sn.vbDone
            · simp [RunState.aKey, hvb]
            · have hbm : sn.bobMeasured = true := hvb_bm hvb
              have hkey_eq :
                  (if (sift m k sn.θ sn.θ').isSome then some sn.key else none) =
                  RunState.aKey .real
                    { x, θ := sn.θ, π, pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                      au, θ' := sn.θ', y := fun i => if sn.θ i == sn.θ' i then x i else r i, kIdeal,
                      aliceSent := sn.aliceSent, sentB := true, takenA := true, takenB := true,
                      passArmed := sn.arrived, announced := some ba, measured := true,
                      baDelivered := sn.baDone, answered := sn.answered, abDelivered := sn.abDone,
                      judged := sn.judged, vbDelivered := true } := by
                dsimp only [RunState.aKey, RunState.pass, RunState.finish, RunState.msg]
                cases hs : sift m k sn.θ sn.θ' with
                | none =>
                  have habort := (honest_abort_iff (hhonest x r) π (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key) au).mpr hs
                  simp only [habort, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                | some p =>
                  have ⟨hA, hB⟩ := honest_keys_agree (hhonest x r) π (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key) au hs
                  have hpass : (bobFinish (ℓ := ℓ) (fun i => if sn.θ i == sn.θ' i then x i else r i) sn.θ'
                      (aliceMsg x sn.θ π (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key) au sn.θ')).1 = true := by
                    rw [hB]
                  have hhash : hash (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key) (rawKey x p π) = sn.key := by
                    dsimp only [offsetEquiv]; simp only [hs]; exact hash_solveOffset A (rawKey x p π) sn.key
                  simp only [hpass, hA, hhash, Option.isSome_some, Bool.and_true, ↓reduceIte]
              have hsift : decide (m + k ≤ (agree sn.θ sn.θ').length) = (sift m k sn.θ sn.θ').isSome := by
                unfold sift; dsimp only; split_ifs <;> simp_all
              simp only [hbm, Bool.true_and, Bool.false_or, hsift, ↓reduceIte, hkey_eq]
          · have hcF := Bool.eq_false_iff.mpr hc
            simp only [hcF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToCl, tensorHom_sample_right]
      · cases b
        · dsimp only [AvailMid, AvailRealCl, availMidHandle, availClHandle]
          by_cases hc : (sn.arrived && !sn.bobMeasured) = true
          · simp only [hc, ↓reduceIte, HProg.eval_draw, HProg.eval_pure,
              mapMidToCl, tensorHom_sample_right]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal => ?_)))))
            let G := ACLang.sample (C := QSys) (Bits n × Bits n) fun x_1 =>
              ACLang.sample (C := QSys) (Bits n) fun x_2 =>
                let st : RunState n m k ℓ t :=
                  { x := x, θ := sn.θ, π := π, pa := (A, (offsetEquiv n m k ℓ sn.θ sn.θ' x π A) sn.key), au := au,
                    θ' := sn.θ', y := fun i => if (sn.θ i == sn.θ' i) = true then x i else x_2 i, kIdeal := kIdeal,
                    aliceSent := sn.aliceSent, sentB := true, takenA := true, takenB := true, passArmed := sn.arrived,
                    announced := some x_1, measured := true, baDelivered := sn.baDone, answered := sn.answered,
                    abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
                writeQ () none ⊗ₘ writeP (C := QSys) st (𝟙_ QSys)
            have h1 : (ACLang.sample (C := QSys) (Bits n × Bits n) fun _ =>
                ACLang.sample (C := QSys) (Bits n) fun _ => G) = G :=
              (ACQuantum.Route.sample_const (X := Bits n × Bits n) _).trans
                (ACQuantum.Route.sample_const (X := Bits n) _)
            exact h1.symm
          · have hcF := Bool.eq_false_iff.mpr hc
            simp only [hcF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToCl, tensorHom_sample_right]
        · dsimp only [AvailMid, AvailRealCl, availMidHandle, availClHandle]
          by_cases hc : (sn.bobMeasured && sn.abDone) = true
          · have hbm : sn.bobMeasured = true := (Bool.and_eq_true _ _).mp hc |>.1
            simp only [hc, ↓reduceIte, HProg.eval_pure, mapMidToCl, tensorHom_sample_right]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun ba =>
              congrArg (ACLang.sample _) (funext fun r => ?_)))))))
            have hkey_eq :
                (if (sift m k sn.θ sn.θ').isSome then some sn.key else none) =
                RunState.bKey .real
                  { x, θ := sn.θ, π, pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                    au, θ' := sn.θ', y := fun i => if sn.θ i == sn.θ' i then x i else r i, kIdeal,
                    aliceSent := sn.aliceSent, sentB := true, takenA := true, takenB := true,
                    passArmed := sn.arrived, announced := some ba, measured := true,
                    baDelivered := sn.baDone, answered := sn.answered, abDelivered := sn.abDone,
                    judged := sn.judged, vbDelivered := sn.vbDone } := by
              dsimp only [RunState.bKey, RunState.finish, RunState.msg]
              cases hs : sift m k sn.θ sn.θ' with
              | none => simp only [aliceMsg, bobFinish, hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              | some p =>
                have ⟨_, hB⟩ := honest_keys_agree (hhonest x r) π (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key) au hs
                have hhash : hash (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key) (rawKey x p π) = sn.key := by
                  dsimp only [offsetEquiv]; simp only [hs]; exact hash_solveOffset A (rawKey x p π) sn.key
                simp only [hB, hhash, Option.isSome_some, ↓reduceIte]
            have hsift : decide (m + k ≤ (agree sn.θ sn.θ').length) = (sift m k sn.θ sn.θ').isSome := by
              unfold sift; dsimp only; split_ifs <;> simp_all
            simp only [hbm, Bool.false_or, hsift, ↓reduceIte, hkey_eq]
          · have hcF := Bool.eq_false_iff.mpr hc
            simp only [hcF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToCl, tensorHom_sample_right]
      · cases f
        dsimp only [AvailMid, AvailRealCl, availMidHandle, availClHandle]
        simp only [HProg.eval_pure, mapMidToCl, tensorHom_sample_right]
        refine congrArg (ACLang.sample _) (funext fun x =>
          congrArg (ACLang.sample _) (funext fun π =>
          congrArg (ACLang.sample _) (funext fun A =>
          congrArg (ACLang.sample _) (funext fun au =>
          congrArg (ACLang.sample _) (funext fun kIdeal =>
          congrArg (ACLang.sample _) (funext fun ba =>
          congrArg (ACLang.sample _) (funext fun r => ?_)))))))
        have hpa_eq : (sn.arrived || sn.aliceSent) =
            (if sn.aliceSent && !sn.bobMeasured && !sn.arrived &&
                (if sn.bobMeasured then some ba else none).isNone then true else sn.arrived) := by
          cases hbm : sn.bobMeasured
          · cases har : sn.arrived <;> cases haS : sn.aliceSent <;> simp
          · have har : sn.arrived = true := hbm_arr hbm
            simp [har]
        simp only [hpa_eq])

theorem obs_avail_mid_false_eq_real (D : AC.Distinguisher (AvailIface ℓ)) :
    (AC.attach D ((AvailMid false n m k ℓ).res.restrict (availRel ℓ))).obs =
      (AC.attach D ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))).obs := by
  let hMid := (availMidToClHomOn n m k ℓ t).restrict (availRel ℓ)
  let hDef := (clDeferToClHomOn n m k ℓ t).restrict (availRel ℓ)
  let hReal := (clDeferToRealHomOn n m k ℓ t).restrict (availRel ℓ)
  exact ((hMid.normalSelf.under D).obs_eq.symm.trans (hMid.normalHom.under D).obs_eq).trans
    (((hDef.normalHom.under D).obs_eq.symm.trans (hDef.normalSelf.under D).obs_eq).trans
      ((hReal.normalSelf.under D).obs_eq.symm.trans (hReal.normalHom.under D).obs_eq))

end ClassicalBridge

/-! ## Assembly: `post_available` -/

/-- **Stage S4**: `post` constructs `KEY_ABORT (Bits ℓ)` with availability error at most `honestAbort n m k`. -/
theorem post_available (n m k ℓ t : ℕ) :
    AC.Available Set.univ
      (assumpRes n m k ℓ t)
      (post n m k ℓ t)
      (KEY_ABORT (C := QSys) (Bits ℓ))
      (postBetaR n m k ℓ t)
      (releaseKey (C := QSys) (Bits ℓ))
      (fun _ => honestAbort n m k) := by
  intro D _
  rw [AC.dist, obs_avail_real n m k ℓ t D, obs_avail_ideal n m k ℓ D,
    ← obs_avail_mid_false_eq_real n m k ℓ t D]
  exact dist_avail_mid n m k ℓ D

end

end ACMDIQKD.PostAvail
