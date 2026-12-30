/-
# The quantum preparation layer of MDI-QKD is secure (`qlayer_secure_holds`)

Fuses the real world (`qlayer` on `MDI_RELAY`) and the ideal world (`qlayer_secure.sim` on
`MDI_MEAS`) into unit-free flat `HSystem`s via `fuse_hsys`, then proves exact `0`-error security
and availability via `HSystem.hom_of_inv_both` / `HSystem.hom_of_ports` + `hprog_simp` + `qroute`.
-/
import ACMDIQKD.Specs
import ACQuantum.Route

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD ACMDIQKD
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACMDIQKD.QLayer

noncomputable section

variable (n : ℕ)

/-- Classical state map from `MDI_MEAS.State n` to `MDI_RELAY.State n`. -/
def mapState (s : MDI_MEAS.State n) : MDI_RELAY.State n :=
  ⟨s.prepA.isSome, s.prepB.isSome, s.takenA, s.takenB, s.passArmed, s.announced⟩

/-- Reachable state invariant on `MDI_MEAS.State n`. -/
def qlayerInv (s : MDI_MEAS.State n) : Prop :=
  (s.takenA → s.prepA.isSome) ∧
  (s.takenB → s.prepB.isSome) ∧
  (s.passArmed → s.prepA.isSome) ∧
  (s.passArmed → s.announced.isNone → !s.takenA)

/-- Quantum wire state for Alice: `prepBB84 x θ` if prepared and not yet taken, else `vacuum n`. -/
def wireAQ (s : MDI_MEAS.State n) : 𝟙_ QSys ⟶ Qubits n :=
  match s.prepA, s.takenA with
  | some (x, θ), false => prepBB84 x θ
  | _, _ => vacuum n

/-- Quantum wire state for Bob: `prepBB84 y θ'` if prepared and not yet taken, else `vacuum n`. -/
def wireBQ (s : MDI_MEAS.State n) : 𝟙_ QSys ⟶ Qubits n :=
  match s.prepB, s.takenB with
  | some (y, θ'), false => prepBB84 y θ'
  | _, _ => vacuum n

/-- State simulation map from `MDI_MEAS n` (`Q = 𝟙_ QSys`) to `MDI_RELAY n` (`Q = Qubits n ⊗ Qubits n`). -/
def mapQ (s : MDI_MEAS.State n) :
    𝟙_ QSys ⟶ AC.reg QSys (MDI_RELAY.State n) ⊗ (Qubits n ⊗ Qubits n) :=
  ((λ_ (𝟙_ QSys)).inv ≫ (wireAQ n s ⊗ₘ wireBQ n s)) ≫
    writeP (C := QSys) (mapState n s) (Qubits n ⊗ Qubits n)

private abbrev idE : AC.Relabel (MDI_RELAY.E n).iface (MDI_RELAY.E n).iface where
  f := id
  hIn _ := rfl
  hOut _ := rfl

local macro "mdi_qroute" : tactic =>
  `(tactic| (
    dsimp only [MDI_MEAS.QState, MDI_RELAY.QState, qlayer.alice.QState, qlayer.bob.QState,
      qlayer_secure.sim.QState, forwardMDI.QState, forwardMDIM.QState,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      MDI_MEAS.H, MDI_MEAS.A, MDI_MEAS.B, MDI_MEAS.E,
      MDI_RELAY.A, MDI_RELAY.B, MDI_RELAY.E,
      forwardMDI.out, forwardMDIM.out, cod, codL, codR]
    qroute [mapQ, wireAQ, wireBQ, mapState]))

set_option maxHeartbeats 800000 in
theorem qlayer_secure_dist :
    AC.Secure Set.univ (MDI_RELAY n) (qlayer n) (MDI_MEAS n)
      ((qlayer_secure.sim n).comp (AC.Converter.relay (idE n)))
      (fun _ => 0) := by
  intro D _
  suffices hq :
      ((MDI_MEAS n).comp (AC.Converter.parR (MDI_MEAS.H n).iface
        ((qlayer_secure.sim n).comp (AC.Converter.relay (idE n))))).q =
      ((MDI_RELAY n).comp ((qlayer n).parL (MDI_RELAY.E n).iface)).q by
    rw [AC.dist_q hq rfl, AC.dist_self]
  apply Eq.trans; · fuse_hsys [MDI_MEAS, qlayer_secure]
  symm; apply Eq.trans; · fuse_hsys [MDI_RELAY, qlayer]
  symm
  refine congrArg (· ≫ _) (ACLang.homOn_toConv_q ?_)
  refine HSystem.hom_of_inv_both _ _ (qlayerInv n)
    { prepA := none, prepB := none, takenA := false, takenB := false,
      passArmed := false, announced := none }
    (by simp [qlayerInv]) (mapQ n) ?_ ?_ ?_
  · hprog_simp [qlayerInv]; simp
  · hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
  · intro j q s hs
    rcases s with ⟨prepA, prepB, takenA, takenB, passArmed, announced⟩
    dsimp only [qlayerInv] at hs
    rcases hs with ⟨htA, htB, hpA, hpAt⟩
    rcases j with (a | b) | e
    · -- `A.Prepare`
      cases a
      cases prepA
      · have hta0 : takenA = false := by cases takenA; rfl; cases htA rfl
        subst hta0
        refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
        hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
      · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
        hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
    · cases b
      · -- `B.Prepare`
        cases prepB
        · have htb0 : takenB = false := by cases takenB; rfl; cases htB rfl
          subst htb0
          cases passArmed
          · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
            hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
          · cases announced
            · cases prepA
              · exfalso; exact Bool.noConfusion (hpA rfl)
              · rename_i xθ
                have hta0 : takenA = false := by
                  have h := hpAt rfl rfl; cases takenA; rfl; cases h
                subst hta0
                refine ⟨by hprog_simp [qlayerInv]; intro _; simp_all, ?_⟩
                hprog_simp [mapQ, wireAQ, wireBQ, mapState]
                simp only [← Category.assoc, AC.Register.comp_case]
                refine case_eq_of_factor (p := 𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv)
                  (q := (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) ?_ ?_
                · mdi_qroute
                · intro ba; mdi_qroute
            · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
              hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
        · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
          hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
      · -- `B.Poll`
        cases prepB
        · cases takenB <;> cases passArmed <;> cases announced <;>
            (refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
             hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute)
        · cases takenB
          · cases passArmed
            · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
              hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
            · cases announced
              · cases prepA
                · exfalso; exact Bool.noConfusion (hpA rfl)
                · rename_i yθ' xθ
                  have hta0 : takenA = false := by
                    have h := hpAt rfl rfl; cases takenA; rfl; cases h
                  subst hta0
                  refine ⟨by hprog_simp [qlayerInv]; intro _; simp_all, ?_⟩
                  hprog_simp [mapQ, wireAQ, wireBQ, mapState]
                  simp only [← Category.assoc, AC.Register.comp_case]
                  refine case_eq_of_factor (p := 𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv)
                    (q := (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) ?_ ?_
                  · mdi_qroute
                  · intro ba; mdi_qroute
              · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
                hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
          · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
            hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
    · cases e
      · -- `E.TakeA`
        cases takenA
        · cases passArmed
          · cases announced
            · cases prepA <;>
                (refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
                 hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute)
            · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
              hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
          · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
            hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
        · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
          hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
      · -- `E.TakeB`
        cases takenB
        · cases announced
          · cases prepB <;>
              (refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
               hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute)
          · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
            hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
        · refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
          hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute
      · -- `E.Announce`
        cases announced <;> cases passArmed <;>
          (refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
           hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute)
      · -- `E.Pass`
        cases prepA <;> cases takenA <;> cases passArmed <;> cases announced <;>
          (refine ⟨by hprog_simp [qlayerInv]; simp_all, ?_⟩
           hprog_simp [mapQ, wireAQ, wireBQ, mapState]; mdi_qroute)

set_option maxHeartbeats 600000 in
theorem qlayer_available :
    AC.Available Set.univ (MDI_RELAY n) (qlayer n) (MDI_MEAS n)
      ((forwardMDI n).comp (qlayer_secure.zeta n)) (forwardMDIM n) (fun _ => 0) := by
  have h := (qlayer_secure_dist n).available (𝒟a := Set.univ)
    (βR := (forwardMDI n).comp (qlayer_secure.zeta n)) (βF := forwardMDIM n) (δ := fun _ => 0) ?_
  · simpa only [add_zero] using h
  · intro D _
    suffices hq :
        ((MDI_MEAS n).comp (AC.Converter.parR (MDI_MEAS.H n).iface
          (((qlayer_secure.sim n).comp (AC.Converter.relay (idE n))).comp
            ((forwardMDI n).comp (qlayer_secure.zeta n))))).q =
        ((MDI_MEAS n).comp (AC.Converter.parR (MDI_MEAS.H n).iface (forwardMDIM n))).q by
      rw [AC.dist_q hq rfl, AC.dist_self]
    apply Eq.trans; · fuse_hsys [MDI_MEAS, qlayer_secure, forwardMDI]
    symm; apply Eq.trans; · fuse_hsys [MDI_MEAS, forwardMDIM]
    symm
    refine congrArg (· ≫ _) (ACLang.hom_toConv_q ?_)
    refine HSystem.hom_of_ports _ _
      (fun s => writeP (C := QSys) s (𝟙_ QSys)) ?_ ?_
    · hprog_simp; mdi_qroute
    · intro j q s
      rcases s with ⟨prepA, prepB, takenA, takenB, passArmed, announced⟩
      rcases j with (a | b) | f
      · cases a
        cases prepA <;> (hprog_simp; mdi_qroute)
      · cases b
        · cases prepB
          · cases passArmed
            · hprog_simp; mdi_qroute
            · cases announced
              · cases prepA
                · hprog_simp; mdi_qroute
                · hprog_simp
                  simp only [← Category.assoc, AC.Register.comp_case]
                  refine case_eq_of_factor (p := (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
                  · mdi_qroute
                  · intro ba; mdi_qroute
              · hprog_simp; mdi_qroute
          · hprog_simp; mdi_qroute
        · cases prepB
          · cases takenB <;> cases passArmed <;> cases announced <;>
              (hprog_simp; mdi_qroute)
          · cases takenB
            · cases passArmed
              · hprog_simp; mdi_qroute
              · cases announced
                · cases prepA
                  · hprog_simp; mdi_qroute
                  · hprog_simp
                    simp only [← Category.assoc, AC.Register.comp_case]
                    refine case_eq_of_factor (p := (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
                    · mdi_qroute
                    · intro ba; mdi_qroute
                · hprog_simp; mdi_qroute
            · hprog_simp; mdi_qroute
      · cases f
        cases prepA <;> cases takenA <;> cases passArmed <;> cases announced <;>
          (hprog_simp; mdi_qroute)

theorem qlayer_secure_holds : qlayer_secure.statement n :=
  ⟨qlayer_available n, qlayer_secure_dist n⟩

end

end ACMDIQKD.QLayer
