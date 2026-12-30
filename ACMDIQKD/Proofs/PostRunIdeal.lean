/-
# Stage S1b: Ideal world fusion and exact simulation (`obs_ideal_eq_both`)

Fuses the ideal world (`post_secure.sim` using `[MDI_MEAS, [AUTH1, [AUTH1_BA, AUTH1_BA]]]` on
`KEY_ABORT (Bits ℓ)`) into one flat `HSystem` (`idealSys`), and proves exact `0`-error equivalence
with `MDIRunBoth .ideal` via an intermediate buffered system `MDIRunIdealBuf`:
1. **`bufToRunHomOn`**: exact `0`-error simulation `MDIRunIdealBuf ⟶ MDIRunBoth .ideal`
   (purely structural eager catchup on `Qubits n ⊗ Qubits n`, zero matrix math).
2. **`bufToIdealHomOn`**: exact `0`-error simulation `MDIRunIdealBuf ⟶ idealSys`
   (reuses the 4 MDI-QKD quantum identities from `PostRun.lean` and factors `catchup` once).
3. **`obs_ideal_eq_both`**: every distinguisher observes the exact same probability on the ideal
   world of `post_secure` and on `MDIRunBoth .ideal`.
-/
import ACMDIQKD.Proofs.PostRun
import ACQKD.StdHsys

open AcSpec ACLang ACStd ACQKD ACQKD.SiftSecrecy
  ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
open ACMDIQKD ACMDIQKD.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACMDIQKD.PostRunIdeal

noncomputable section

variable (n m k ℓ t : ℕ)

/-! ## Fusing the ideal world (`post_secure.sim` on `KEY_ABORT (Bits ℓ)` + `assumpSys`) -/

abbrev SimHAssumpIface : AC.Interface QSys :=
  ((MDI_MEAS.A n).iface ⊕ᵢ (MDI_MEAS.B n).iface) ⊕ᵢ
    ((AUTH1.H (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
      ((AUTH1_BA.H (C := QSys) (BobMsg n)).iface ⊕ᵢ
        (AUTH1_BA.H (C := QSys) Bool).iface))

abbrev SimHAssumpQ : QIface QSys :=
  ((MDI_MEAS.A n).sum (MDI_MEAS.B n)).sum
    (((QIface.ofCIface (AUTH1.A (C := QSys) (AliceMsg n m k ℓ t))).sum
        (QIface.ofCIface (AUTH1.B (C := QSys) (AliceMsg n m k ℓ t)))).sum
      (((QIface.ofCIface (AUTH1_BA.A (C := QSys) (BobMsg n))).sum
          (QIface.ofCIface (AUTH1_BA.B (C := QSys) (BobMsg n)))).sum
        ((QIface.ofCIface (AUTH1_BA.A (C := QSys) Bool)).sum
          (QIface.ofCIface (AUTH1_BA.B (C := QSys) Bool)))))

abbrev SimEPostIface : AC.Interface QSys :=
  (MDI_MEAS.E n).iface ⊕ᵢ
    ((AUTH1.E (C := QSys) (AliceMsg n m k ℓ t)).sum
      ((AUTH1_BA.E (C := QSys) (BobMsg n)).sum (AUTH1_BA.E (C := QSys) Bool))).iface

abbrev mSimInRel :
    AC.Relabel ((KeyE ℓ).iface ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      ((KeyE ℓ).iface ⊕ᵢ (SimHAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)) :=
  { f := id,
    hIn := fun j => by rcases j with e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl,
    hOut := fun j => by rcases j with e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl }

abbrev mSimOutRel : AC.Relabel (SimEPostIface n m k ℓ t) (EPostIface n m k ℓ t) :=
  { f := id,
    hIn := fun j => by rcases j with e | e | e | e <;> rfl,
    hOut := fun j => by rcases j with e | e | e | e <;> rfl }

abbrev idealSimConv : AC.Converter (KeyE ℓ).iface (EPostIface n m k ℓ t) :=
  ((AC.Converter.relay (AC.Relabel.rightUnitorInv (KeyE ℓ).iface)).comp
    ((AC.Converter.parR (KeyE ℓ).iface (assumpRes n m k ℓ t)).comp
      ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp
        (post_secure.sim n m k ℓ t)))).comp
    (AC.Converter.relay (mSimOutRel n m k ℓ t))

private abbrev idealBaseRel :
    QRelabel (((KeyH ℓ).sum (KeyE ℓ)).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))
      ((KeyH ℓ).sum ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t)))) where
  f | .inl h => .inl (.inl h)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr (.inl h)) => .inr (.inl h)
    | .inr (.inr (.inr e)) => .inr (.inr e)
  hQ j := by rcases j with h | e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl
  hqIn j := by rcases j with h | e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl
  hA j := by rcases j with h | e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl
  hqOut j := by rcases j with h | e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl

abbrev idealBase : HSystem (QIface.empty (C := QSys))
    ((KeyH ℓ).sum ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t)))) :=
  (HSystem.par (keyAbortFlatHsys (Bits ℓ)) (assumpSys n m k ℓ t)).relabel (idealBaseRel n m k ℓ t)

local instance instNonemptyAssumpS (n m k ℓ t : ℕ) :
    Nonempty ((((Option Bool × Bool) × Option (BobMsg n) × Bool) ×
      Option (AliceMsg n m k ℓ t) × Bool) × MDI_MEAS.State n) :=
  ⟨((((none, false), (none, false)), (none, false)),
    { prepA := none, prepB := none, takenA := false, takenB := false,
      passArmed := false, announced := none })⟩

local instance instNonemptyIdealBaseS (n m k ℓ t : ℕ) : Nonempty (idealBase n m k ℓ t).S :=
  ⟨(Classical.arbitrary _,
   { key := zeroBits ℓ, startedA := false, startedB := false, forA := none, forB := none,
     newStartA := false, newGetA := false, newStartB := false, newGetB := false })⟩

abbrev idealSys : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) :=
  HSystem.besideR (post_secure.sim.hsys n m k ℓ t) (idealBase n m k ℓ t)

private abbrev idealZpar :
    AC.Resource (((KeyH ℓ).iface ⊕ᵢ (KeyE ℓ).iface) ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)) :=
  AC.Resource.par (KEY_ABORT (C := QSys) (Bits ℓ)).toRes (assumpRes n m k ℓ t).toRes

private abbrev idealZassoc :
    AC.Resource ((KeyH ℓ).iface ⊕ᵢ ((KeyE ℓ).iface ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))) :=
  (idealZpar n m k ℓ t).restrict
    (AC.Relabel.assoc (KeyH ℓ).iface (KeyE ℓ).iface (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))

private def mSimInFlat :
    AC.Relabel ((KeyE ℓ).iface ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t))).iface :=
  { f := fun
      | .inl e => .inl e
      | .inr (.inl h) => .inr (.inl ((hAssumpRel n m k ℓ t).f h))
      | .inr (.inr e) => .inr (.inr ((ePostRel n m k ℓ t).f e)),
    hIn := fun j => by rcases j with e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl,
    hOut := fun j => by rcases j with e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl }

private def idealBaseHom :
    AC.Resource.Hom
      ((idealBase n m k ℓ t).res.restrict
        (QIface.sumRelabel (KeyH ℓ) ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t)))))
      ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInFlat n m k ℓ t))) := by
  let mAssump := sumFlatRel (hAssumpRel n m k ℓ t) (ePostRel n m k ℓ t)
  let mKey := sumFlatRel (AC.Relabel.id (KeyH ℓ).iface) (AC.Relabel.id (KeyE ℓ).iface)
  let hPar : AC.Resource.Hom
      (((HSystem.par (keyAbortFlatHsys (Bits ℓ)) (assumpSys n m k ℓ t)).res.restrict
          (QIface.sumRelabel ((KeyH ℓ).sum (KeyE ℓ)) ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))).restrict
        (AC.Relabel.sum mKey mAssump))
      (idealZpar n m k ℓ t) :=
    ((HSystem.parHom (keyAbortFlatHsys (Bits ℓ)) (assumpSys n m k ℓ t)).restrict _).comp
      ((parRestrictIso (keyAbortFlatHsys (Bits ℓ)).res (assumpSys n m k ℓ t).res mKey mAssump).toHom.comp
        ((AC.Resource.Hom.parL (keyAbortFlatHsysHom (Bits ℓ)) _).comp
          (AC.Resource.Hom.parR _ (assumpSysHom n m k ℓ t))))
  let P := (HSystem.par (keyAbortFlatHsys (Bits ℓ)) (assumpSys n m k ℓ t)).res
  let r0 := QIface.sumRelabel ((KeyH ℓ).sum (KeyE ℓ)) ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))
  let r1 := AC.Relabel.sum mKey mAssump
  let r2 := (AC.Relabel.assoc (KeyH ℓ).iface (KeyE ℓ).iface (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)).comp
      (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInFlat n m k ℓ t))
  let rSrc := (idealBaseRel n m k ℓ t).toRelabel.comp
      (QIface.sumRelabel (KeyH ℓ) ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t))))
  let rTarget := r0.comp (r1.comp r2)
  let h1a := (HSystem.relabelIso (HSystem.par (keyAbortFlatHsys (Bits ℓ)) (assumpSys n m k ℓ t)) (idealBaseRel n m k ℓ t)).restrict
      (QIface.sumRelabel (KeyH ℓ) ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t))))
  let h1b := AC.restrictRestrictIso (idealBaseRel n m k ℓ t).toRelabel
      (QIface.sumRelabel (KeyH ℓ) ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t)))) P
  let h1c := AC.restrictCongrIso rSrc rTarget
      (fun j => by rcases j with h | (e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e))) <;> rfl) P
  let h1d := (AC.restrictRestrictIso r0 (r1.comp r2) P).symm
  let h1e := (AC.restrictRestrictIso r1 r2 (P.restrict r0)).symm
  let h1 := h1a.trans (h1b.trans (h1c.trans (h1d.trans h1e)))
  let h2 := AC.restrictRestrictIso
      (AC.Relabel.assoc (KeyH ℓ).iface (KeyE ℓ).iface (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInFlat n m k ℓ t)) (idealZpar n m k ℓ t)
  exact h1.toHom.comp ((hPar.restrict r2).comp h2.symm.toHom)

private def idealSimAttachHom :
    AC.Resource.Hom
      ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      ((AC.attach (AC.Converter.parR (KeyH ℓ).iface (post_secure.sim n m k ℓ t))
        ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInRel n m k ℓ t)))).restrict
          (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimOutRel n m k ℓ t))) := by
  let h1a : AC.Resource.Hom
      ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      ((AC.attach (AC.Converter.parR (KeyH ℓ).iface (post_secure.sim.hsys n m k ℓ t).conv)
          ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInFlat n m k ℓ t)))).restrict
        (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (ePostRel n m k ℓ t))) :=
    ((AC.restrictRestrictIso (QIface.sumRelabel (KeyH ℓ) (EPost n m k ℓ t))
        (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (ePostRel n m k ℓ t))
        (idealSys n m k ℓ t).res).symm.toHom).comp
      (((HSystem.besideRHom (post_secure.sim.hsys n m k ℓ t) (idealBase n m k ℓ t)).comp
        (AC.Resource.Hom.under _ (idealBaseHom n m k ℓ t))).restrict _)
  let mSimI_raw : AC.Relabel ((KeyE ℓ).iface ⊕ᵢ (SimHAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t))).iface :=
    { f := id, hIn := by ports_rfl, hOut := by ports_rfl }
  let mSimO_raw : AC.Relabel (EPost n m k ℓ t).iface (SimEPostIface n m k ℓ t) :=
    { f := id, hIn := by ports_rfl, hOut := by ports_rfl }
  have hsim : post_secure.sim n m k ℓ t = (post_secure.sim.hsys n m k ℓ t).convOn mSimI_raw mSimO_raw := rfl
  let Z1 := (idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInRel n m k ℓ t))
  let hZ : AC.Resource.Iso
      ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInFlat n m k ℓ t)))
      (Z1.restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) mSimI_raw)) :=
    (AC.restrictCongrIso _
        ((AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInRel n m k ℓ t)).comp
          (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) mSimI_raw))
        (fun j => by rcases j with h | (e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e))) <;> rfl) _).trans
      (AC.restrictRestrictIso _ _ _).symm
  let h1b : AC.Resource.Iso
      ((AC.attach (AC.Converter.parR (KeyH ℓ).iface (post_secure.sim.hsys n m k ℓ t).conv)
          ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInFlat n m k ℓ t)))).restrict
        (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (ePostRel n m k ℓ t)))
      ((AC.attach (AC.Converter.parR (KeyH ℓ).iface (post_secure.sim n m k ℓ t)) Z1).restrict
        (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimOutRel n m k ℓ t))) :=
    ((AC.restrictCongrIso (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (ePostRel n m k ℓ t))
        ((AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) mSimO_raw).comp
          (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimOutRel n m k ℓ t)))
        (fun j => by rcases j with h | (e | e | e | e) <;> rfl) _).trans
      ((AC.restrictRestrictIso _ _ _).symm.trans
        ((((AC.Resource.Iso.under _ hZ).restrict _).trans
          (hsim ▸ (convOn_parR_iso (post_secure.sim.hsys n m k ℓ t) mSimI_raw mSimO_raw Z1).symm)).restrict _)))
  exact h1a.comp h1b.toHom

def idealFusedHom :
    AC.Resource.Hom ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      (AC.attach (AC.Converter.parR (KeyH ℓ).iface (idealSimConv n m k ℓ t)) (KEY_ABORT (C := QSys) (Bits ℓ)).toRes) := by
  let Zkey := (KEY_ABORT (C := QSys) (Bits ℓ)).toRes
  let ZkeyR := Zkey.restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (AC.Relabel.rightUnitorInv (KeyE ℓ).iface))
  let hRight : AC.Resource.Iso (idealZassoc n m k ℓ t)
      (AC.attach (AC.Converter.parR (KeyH ℓ).iface (AC.Converter.parR (KeyE ℓ).iface (assumpRes n m k ℓ t))) ZkeyR) := by
    let h1 := AC.parRParRIso (assumpRes n m k ℓ t) (KeyH ℓ).iface (KeyE ℓ).iface ZkeyR
    let h2 := AC.parRIso (ZkeyR.restrict (AC.Relabel.assocInv (KeyH ℓ).iface (KeyE ℓ).iface _))
      (assumpRes n m k ℓ t)
    let hL : AC.Resource.Iso
        ((ZkeyR.restrict (AC.Relabel.assocInv (KeyH ℓ).iface (KeyE ℓ).iface _)).restrictL) Zkey :=
      (AC.restrictLIso _).trans
        ((AC.restrictRestrictIso _ _ _).trans
          ((AC.restrictRestrictIso _ _ _).trans
            (AC.restrictIdIso _ (fun j => by rcases j with h | e <;> rfl) Zkey)))
    exact (h1.trans ((h2.trans (hL.parL (assumpRes n m k ℓ t).toRes)).restrict _)).symm
  let Zpar := AC.attach (AC.Converter.parR (KeyH ℓ).iface (AC.Converter.parR (KeyE ℓ).iface (assumpRes n m k ℓ t))) ZkeyR
  let hSimInIso : AC.Resource.Iso
      ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimInRel n m k ℓ t)))
      (AC.attach (AC.Converter.parR (KeyH ℓ).iface (AC.Converter.relay (mSimInRel n m k ℓ t))) Zpar) :=
    (hRight.restrict _).trans (AC.relayParRIso (mSimInRel n m k ℓ t) (KeyH ℓ).iface Zpar).symm
  let rOut := AC.Relabel.sum (AC.Relabel.id (KeyH ℓ).iface) (mSimOutRel n m k ℓ t)
  let h2 := (idealSimAttachHom n m k ℓ t).comp ((AC.Resource.Iso.under _ hSimInIso).restrict rOut).toHom
  let h3 := ((AC.compParRIso (AC.Converter.relay (mSimInRel n m k ℓ t)) (post_secure.sim n m k ℓ t) (KeyH ℓ).iface Zpar).symm).restrict rOut
  let h4 := ((AC.compParRIso (AC.Converter.parR (KeyE ℓ).iface (assumpRes n m k ℓ t))
    ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp (post_secure.sim n m k ℓ t)) (KeyH ℓ).iface ZkeyR).symm).restrict rOut
  let h5 := (AC.relayParRIso (AC.Relabel.rightUnitorInv (KeyE ℓ).iface) (KeyH ℓ).iface Zkey).symm
  let Cinner := (AC.Converter.relay (AC.Relabel.rightUnitorInv (KeyE ℓ).iface)).comp
    ((AC.Converter.parR (KeyE ℓ).iface (assumpRes n m k ℓ t)).comp
      ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp (post_secure.sim n m k ℓ t)))
  let h6 := ((AC.compParRIso (AC.Converter.relay (AC.Relabel.rightUnitorInv (KeyE ℓ).iface))
    ((AC.Converter.parR (KeyE ℓ).iface (assumpRes n m k ℓ t)).comp
      ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp (post_secure.sim n m k ℓ t))) (KeyH ℓ).iface Zkey).symm).restrict rOut
  let Zinner := AC.attach (AC.Converter.parR (KeyH ℓ).iface Cinner) Zkey
  let h7 := (AC.relayParRIso (mSimOutRel n m k ℓ t) (KeyH ℓ).iface Zinner).symm.trans
      (AC.compParRIso Cinner (AC.Converter.relay (mSimOutRel n m k ℓ t)) (KeyH ℓ).iface Zkey).symm
  exact h2.comp (h3.toHom.comp (h4.toHom.comp (((AC.Resource.Iso.under _ h5).restrict rOut).toHom.comp
    (h6.toHom.comp h7.toHom))))

/-! ## Intermediate buffered system `MDIRunIdealBuf` -/

/-- State of `MDIRunIdealBuf`: a `RunState` plus the 6 `KEY_ABORT` buffer flags. -/
structure BufState (n m k ℓ t : ℕ) where
  run       : RunState n m k ℓ t
  startedA  : Bool
  startedB  : Bool
  newStartA : Bool
  newGetA   : Bool
  newStartB : Bool
  newGetB   : Bool
  deriving DecidableEq

def BufState.equivTuple (n m k ℓ t : ℕ) :
    BufState n m k ℓ t ≃ RunState n m k ℓ t × (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) where
  toFun b := (b.run, (((b.startedA, b.startedB), (b.newStartA, b.newGetA)), (b.newStartB, b.newGetB)))
  invFun p := ⟨p.1, p.2.1.1.1, p.2.1.1.2, p.2.1.2.1, p.2.1.2.2, p.2.2.1, p.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨_, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩⟩; rfl

instance (n m k ℓ t : ℕ) : Fintype (BufState n m k ℓ t) :=
  Fintype.ofEquiv _ (BufState.equivTuple n m k ℓ t).symm

instance (n m k ℓ t : ℕ) : Nonempty (BufState n m k ℓ t) :=
  ⟨⟨Classical.arbitrary _, false, false, false, false, false, false⟩⟩

instance (n m k ℓ t : ℕ) : CanHold QSys (BufState n m k ℓ t) :=
  CanHold.ofEquiv (BufState.equivTuple n m k ℓ t).symm

/-- Reachability invariant on `BufState`. -/
def bufInv {n m k ℓ t : ℕ} (b : BufState n m k ℓ t) : Prop :=
  runInv b.run ∧
  (b.startedA = (b.run.aliceSent || b.newStartA)) ∧
  (b.startedB = (b.run.sentB || b.newStartB)) ∧
  (b.newGetA → b.startedA) ∧
  (b.newGetB → b.startedB)

/-- Pure classical tail of `bufCatchup`: flush deferred `newGetA` / `newGetB` flags. -/
private def bufFinish {n m k ℓ t : ℕ} (nGA nGB : Bool) (r2 : RunState n m k ℓ t) :
    RunState n m k ℓ t :=
  let r3 := if nGA && r2.baDelivered && !r2.answered then { r2 with answered := true } else r2
  if nGB && r3.abDelivered && !r3.judged then { r3 with judged := true } else r3

/-- Deferred `B.Start` / `catchup` step on `Qubits n ⊗ Qubits n` returning the caught-up `RunState`. -/
def bufCatchup (n m k ℓ t : ℕ) (b : BufState n m k ℓ t) :
    HProg (QIface.empty (C := QSys))
      (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
      (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
      (RunState n m k ℓ t) :=
  let r1 := if b.newStartA && !b.run.aliceSent then { b.run with aliceSent := true } else b.run
  if b.newStartB && !r1.measured then
    if r1.passArmed && r1.announced.isNone && (!r1.sentB || !r1.takenB) then
      .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
      .map (prepHonestQ n) <|
      .meas (Bits n) inferInstance (eprMeasAQ r1.θ) fun x' =>
      .meas (Bits n) inferInstance (eprMeasBQ r1.θ') fun y' =>
      .map (eprResetQ n) <|
        .pure (bufFinish b.newGetA b.newGetB
          { r1 with
            x := x', y := y', sentB := true, takenA := true, takenB := true,
            announced := some ba, measured := true })
    else
      match r1.announced with
      | none => .pure (bufFinish b.newGetA b.newGetB { r1 with sentB := true })
      | some (b0, a0) =>
          .map (prepAdvQ n r1.takenA r1.takenB b0 a0) <|
          .meas (Bits n) inferInstance (eprMeasAQ r1.θ) fun x' =>
          .meas (Bits n) inferInstance (eprMeasBQ r1.θ') fun y' =>
          .map (eprResetQ n) <|
            .pure (bufFinish b.newGetA b.newGetB { r1 with x := x', y := y', sentB := true, measured := true })
  else
    .pure (bufFinish b.newGetA b.newGetB r1)

def bufInit (n m k ℓ t : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n ⊗ Qubits n) (BufState n m k ℓ t) :=
  (runInit n m k ℓ t).bind fun r =>
    .pure ⟨r, false, false, false, false, false, false⟩

def bufHandle (n m k ℓ t : ℕ) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → BufState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).A j × BufState n m k ℓ t)
  | .inl (.inl .Start), _, b =>
      .pure ((), { b with startedA := true, newStartA := true })
  | .inl (.inl .Get), _, b =>
      if !b.startedA then .pure (none, b)
      else .pure (if b.run.vbDelivered && b.run.pass then some b.run.kIdeal else none,
        { b with newGetA := true })
  | .inl (.inr .Start), _, b =>
      .pure ((), { b with startedB := true, newStartB := true })
  | .inl (.inr .Get), _, b =>
      if !b.startedB then .pure (none, b)
      else .pure (if b.run.abDelivered && b.run.pass then some b.run.kIdeal else none,
        { b with newGetB := true })
  | .inr (.inl .TakeA), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inl .TakeA)) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)
  | .inr (.inl .TakeB), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inl .TakeB)) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)
  | .inr (.inl .Announce), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inl .Announce)) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)
  | .inr (.inl .Pass), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inl .Pass)) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)
  | .inr (.inr (.inl eab)), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inr (.inl eab))) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)
  | .inr (.inr (.inr (.inl eba))), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inr (.inr (.inl eba)))) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)
  | .inr (.inr (.inr (.inr evb))), q, b =>
      (bufCatchup n m k ℓ t b).bind fun r' =>
        (runBothHandle .ideal n m k ℓ t (.inr (.inr (.inr (.inr evb)))) q r').bind fun res =>
          .pure (res.1, ⟨res.2, b.startedA, b.startedB, false, false, false, false⟩)

abbrev MDIRunIdealBuf : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := BufState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := bufInit n m k ℓ t
  handle := bufHandle n m k ℓ t

set_option maxHeartbeats 800000 in
private theorem bufCatchup_inv {n m k ℓ t : ℕ} (b : BufState n m k ℓ t) (hb : bufInv b) :
    HProg.All (fun r => runInv r ∧ b.startedA = r.aliceSent ∧ b.startedB = r.sentB)
      (bufCatchup n m k ℓ t b) := by
  rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
    stA, stB, nSA, nGA, nSB, nGB⟩
  dsimp only [bufInv] at hb
  dsimp only at hb ⊢
  rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
  dsimp only [runInv] at hrun
  rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  rw [hstA] at hnGA ⊢
  rw [hstB] at hnGB ⊢
  have hfinish : ∀ r2 : RunState n m k ℓ t,
      runInv r2 →
      (aliceSent || nSA) = r2.aliceSent →
      (sentB || nSB) = r2.sentB →
      runInv (bufFinish nGA nGB r2) ∧
      (aliceSent || nSA) = (bufFinish nGA nGB r2).aliceSent ∧
      (sentB || nSB) = (bufFinish nGA nGB r2).sentB := by
    intro r2 hr2 hA2 hB2
    dsimp only [bufFinish]
    rcases r2 with ⟨_, _, _, _, _, _, _, _, aS, sB, tA, tB, pA, an, ms, baD, anW, abD, jd, vbD⟩
    dsimp only [runInv] at hr2 ⊢
    rcases hr2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have haGA : nGA = true → aS = true := fun h => hA2.symm.trans (hnGA h)
    by_cases hA : nGA && baD && !anW
    · simp only [hA, ↓reduceIte]
      by_cases hB : nGB && abD && !jd
      · simp only [hB, ↓reduceIte]; refine ⟨?_, hA2, hB2⟩
        cases baD <;> cases anW <;> cases abD <;> cases jd <;> simp_all
      · simp only [hB, Bool.false_eq_true, ↓reduceIte]; refine ⟨?_, hA2, hB2⟩
        cases baD <;> cases anW <;> cases abD <;> cases jd <;> simp_all
    · simp only [hA, Bool.false_eq_true, ↓reduceIte]
      by_cases hB : nGB && abD && !jd
      · simp only [hB, ↓reduceIte]; refine ⟨?_, hA2, hB2⟩
        cases baD <;> cases anW <;> cases abD <;> cases jd <;> simp_all
      · simp only [hB, Bool.false_eq_true, ↓reduceIte]; refine ⟨?_, hA2, hB2⟩
        cases baD <;> cases anW <;> cases abD <;> cases jd <;> simp_all
  dsimp only [bufCatchup]
  cases nSB
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; hprog_simp
    cases hA : (nSA && !aliceSent)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfin := hfinish
        { x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
          announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered }
        (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
      simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
      exact hfin
    · simp only [↓reduceIte]
      have hfin := hfinish
        { x, θ, π, pa, au, θ', y, kIdeal, aliceSent := true, sentB, takenA, takenB, passArmed,
          announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered }
        (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
      simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
      exact hfin
  · cases measured
    · simp only [Bool.true_and, Bool.not_false, ↓reduceIte]
      cases hA : (nSA && !aliceSent)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
        · simp only [hHon, ↓reduceIte]; hprog_simp; intro ba x' y'
          have hfin := hfinish
            { x := x', θ, π, pa, au, θ', y := y', kIdeal, aliceSent, sentB := true,
              takenA := true, takenB := true, passArmed, announced := some ba, measured := true,
              baDelivered, answered, abDelivered, judged, vbDelivered }
            (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
          simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
          exact hfin
        · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
          cases announced with
          | none =>
            hprog_simp
            have hfin := hfinish
              { x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB := true,
                takenA, takenB, passArmed, announced := none, measured := false,
                baDelivered, answered, abDelivered, judged, vbDelivered }
              (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
            simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
            exact hfin
          | some ba =>
            hprog_simp; intro x' y'
            have hfin := hfinish
              { x := x', θ, π, pa, au, θ', y := y', kIdeal, aliceSent, sentB := true,
                takenA, takenB, passArmed, announced := some ba, measured := true,
                baDelivered, answered, abDelivered, judged, vbDelivered }
              (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
            simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
            exact hfin
      · simp only [↓reduceIte]
        by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
        · simp only [hHon, ↓reduceIte]; hprog_simp; intro ba x' y'
          have hfin := hfinish
            { x := x', θ, π, pa, au, θ', y := y', kIdeal, aliceSent := true, sentB := true,
              takenA := true, takenB := true, passArmed, announced := some ba, measured := true,
              baDelivered, answered, abDelivered, judged, vbDelivered }
            (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
          simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
          exact hfin
        · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
          cases announced with
          | none =>
            hprog_simp
            have hfin := hfinish
              { x, θ, π, pa, au, θ', y, kIdeal, aliceSent := true, sentB := true,
                takenA, takenB, passArmed, announced := none, measured := false,
                baDelivered, answered, abDelivered, judged, vbDelivered }
              (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
            simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
            exact hfin
          | some ba =>
            hprog_simp; intro x' y'
            have hfin := hfinish
              { x := x', θ, π, pa, au, θ', y := y', kIdeal, aliceSent := true, sentB := true,
                takenA, takenB, passArmed, announced := some ba, measured := true,
                baDelivered, answered, abDelivered, judged, vbDelivered }
              (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp)
            simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or] at hfin ⊢
            exact hfin
    · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; hprog_simp
      have hsT : sentB = true := hmsS rfl
      cases hA : (nSA && !aliceSent)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfin := hfinish
          { x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
            announced, measured := true, baDelivered, answered, abDelivered, judged, vbDelivered }
          (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp [hsT])
        simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, hsT] at hfin ⊢
        exact hfin
      · simp only [↓reduceIte]
        have hfin := hfinish
          { x, θ, π, pa, au, θ', y, kIdeal, aliceSent := true, sentB, takenA, takenB, passArmed,
            announced, measured := true, baDelivered, answered, abDelivered, judged, vbDelivered }
          (by dsimp only [runInv]; simp_all) (by cases nSA <;> cases aliceSent <;> simp_all) (by simp [hsT])
        simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, hsT] at hfin ⊢
        exact hfin

private theorem runBothHandle_E_preserves_flags {n m k ℓ t : ℕ}
    (e : (EPost n m k ℓ t).Port) (q : (EPost n m k ℓ t).Q e) (r : RunState n m k ℓ t)
    (hr : runInv r) :
    HProg.All (fun res => runInv res.2 ∧ res.2.aliceSent = r.aliceSent ∧ res.2.sentB = r.sentB)
      (runBothHandle .ideal n m k ℓ t (.inr e) q r) := by
  rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hr
  rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  rcases e with em | eab | eba | evb
  · cases em <;> (dsimp only [runBothHandle]; hprog_simp [runInv]; try split_ifs) <;> simp_all
  · cases eab <;> (dsimp only [runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all
  · cases eba <;> (dsimp only [runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all
  · cases evb <;> (dsimp only [runBothHandle]; hprog_simp [runInv]; simp_all)
    intro h; cases h <;> simp_all

private theorem bufInv_init (n m k ℓ t : ℕ) :
    HProg.All (fun b => bufInv b) (MDIRunIdealBuf n m k ℓ t).init := by
  dsimp only [MDIRunIdealBuf, bufInit, runInit]
  hprog_simp [bufInv, runInv]; simp

private theorem hprog_all_bind {A B C : QSys} {X Y : Type}
    {P : X → Prop} {Q : Y → Prop}
    {p : HProg (QIface.empty (C := QSys)) A B X}
    {k : X → HProg (QIface.empty (C := QSys)) B C Y}
    (hp : HProg.All P p) (hk : ∀ x, P x → HProg.All Q (k x)) :
    HProg.All Q (p.bind k) := by
  induction p with
  | pure x => exact hk x hp
  | map f p ih => exact ih hp hk
  | draw T _ _ _ f ih => exact fun t => ih t (hp t) hk
  | meas T _ _ f ih => exact fun t => ih t (hp t) hk
  | ask j => exact nomatch j

private theorem bufInv_step (n m k ℓ t : ℕ)
    (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j) (b : BufState n m k ℓ t)
    (hb : bufInv b) :
    HProg.All (fun r => bufInv r.2) ((MDIRunIdealBuf n m k ℓ t).handle j q b) := by
  rcases j with (a | bPort) | (em | eab | eba | evb)
  · cases a
    · dsimp only [MDIRunIdealBuf, bufHandle]; hprog_simp [bufInv]
      rcases hb with ⟨hr, hA, hB, hGA, hGB⟩; simp_all
    · dsimp only [MDIRunIdealBuf, bufHandle]
      cases hstA : b.startedA <;> (hprog_simp [bufInv]; rcases hb with ⟨hr, hA, hB, hGA, hGB⟩; simp_all)
  · cases bPort
    · dsimp only [MDIRunIdealBuf, bufHandle]; hprog_simp [bufInv]
      rcases hb with ⟨hr, hA, hB, hGA, hGB⟩; simp_all
    · dsimp only [MDIRunIdealBuf, bufHandle]
      cases hstB : b.startedB <;> (hprog_simp [bufInv]; rcases hb with ⟨hr, hA, hB, hGA, hGB⟩; simp_all)
  · cases em
    · dsimp only [MDIRunIdealBuf, bufHandle]
      refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
      refine hprog_all_bind (runBothHandle_E_preserves_flags (.inl .TakeA) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
      simp only [HProg.All, bufInv]; exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩
    · dsimp only [MDIRunIdealBuf, bufHandle]
      refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
      refine hprog_all_bind (runBothHandle_E_preserves_flags (.inl .TakeB) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
      simp only [HProg.All, bufInv]; exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩
    · dsimp only [MDIRunIdealBuf, bufHandle]
      refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
      refine hprog_all_bind (runBothHandle_E_preserves_flags (.inl .Announce) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
      simp only [HProg.All, bufInv]; exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩
    · dsimp only [MDIRunIdealBuf, bufHandle]
      refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
      refine hprog_all_bind (runBothHandle_E_preserves_flags (.inl .Pass) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
      simp only [HProg.All, bufInv]; exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩
  · dsimp only [MDIRunIdealBuf, bufHandle]
    refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
    refine hprog_all_bind (runBothHandle_E_preserves_flags (.inr (.inl eab)) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
    simp only [HProg.All, bufInv]
    exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩
  · dsimp only [MDIRunIdealBuf, bufHandle]
    refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
    refine hprog_all_bind (runBothHandle_E_preserves_flags (.inr (.inr (.inl eba))) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
    simp only [HProg.All, bufInv]
    exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩
  · dsimp only [MDIRunIdealBuf, bufHandle]
    refine hprog_all_bind (bufCatchup_inv b hb) fun r' ⟨hr', hA', hB'⟩ => ?_
    refine hprog_all_bind (runBothHandle_E_preserves_flags (.inr (.inr (.inr evb))) q r' hr') fun res ⟨hr2, hA2, hB2⟩ => ?_
    simp only [HProg.All, bufInv]
    exact ⟨hr2, by simp [hA', hA2], by simp [hB', hB2], by simp, by simp⟩

/-! ## Hop 2: Exact `0`-error simulation `MDIRunIdealBuf ⟶ MDIRunBoth .ideal` -/

/-- Eagerly execute `bufCatchup` to map `MDIRunIdealBuf` to `MDIRunBoth .ideal`. -/
def mapBufToRun (n m k ℓ t : ℕ) (b : BufState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  (λ_ (Qubits n ⊗ Qubits n)).inv ≫
    (bufCatchup n m k ℓ t b).eval (fun r =>
      (λ_ (Qubits n ⊗ Qubits n)).hom ≫ writeP (C := QSys) r (Qubits n ⊗ Qubits n))

private theorem bufCatchup_clean {n m k ℓ t : ℕ} (r : RunState n m k ℓ t) (stA stB : Bool) :
    bufCatchup n m k ℓ t ⟨r, stA, stB, false, false, false, false⟩ = .pure r := by
  simp [bufCatchup, bufFinish]

private theorem mapBufToRun_clean {n m k ℓ t : ℕ} (r : RunState n m k ℓ t) (stA stB : Bool) :
    mapBufToRun n m k ℓ t ⟨r, stA, stB, false, false, false, false⟩ =
      writeP (C := QSys) r (Qubits n ⊗ Qubits n) := by
  dsimp only [mapBufToRun]
  rw [bufCatchup_clean, HProg.eval_pure, Iso.inv_hom_id_assoc]

private theorem whisker_unit_eq {A B : QSys} (f : 𝟙_ QSys ⊗ A ⟶ 𝟙_ QSys ⊗ B) :
    (𝟙 (𝟙_ QSys) ⊗ₘ ((λ_ A).inv ≫ f ≫ (λ_ B).hom)) = f := by
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  have h1 : 𝟙_ QSys ◁ (λ_ A).inv = (λ_ (𝟙_ QSys ⊗ A)).inv := by monoidal
  have h2 : 𝟙_ QSys ◁ (λ_ B).hom = (λ_ (𝟙_ QSys ⊗ B)).hom := by monoidal
  rw [h1, h2, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eval_bufCatchup_tensor {n m k ℓ t : ℕ} {Q : Type} [CanHold QSys Q] {D : QSys}
    (q : Q) (b : BufState n m k ℓ t)
    (step : packQ (C := QSys) Q none ⊗ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) ⟶ D) :
    (writeQ (C := QSys) q none ⊗ₘ mapBufToRun n m k ℓ t b) ≫ step =
    (bufCatchup n m k ℓ t b).eval (fun r =>
      (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) r (Qubits n ⊗ Qubits n)) ≫ step) := by
  have hsplit : ∀ {Q₁ Q₂ : QSys} (f : 𝟙_ QSys ⊗ Q₁ ⟶ 𝟙_ QSys ⊗ Q₂)
      (k : 𝟙_ QSys ⊗ Q₂ ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)),
      (writeQ (C := QSys) q none ⊗ₘ ((λ_ Q₁).inv ≫ f ≫ k)) =
      f ≫ (writeQ (C := QSys) q none ⊗ₘ ((λ_ Q₂).inv ≫ k)) := by
    intro Q₁ Q₂ f k
    have h1 : (𝟙 (𝟙_ QSys) ⊗ₘ ((λ_ Q₁).inv ≫ f ≫ (λ_ Q₂).hom)) = f := by
      rw [MonoidalCategory.id_tensorHom, ← Category.comp_id (𝟙_ QSys ◁ _), ← Iso.hom_inv_id (λ_ Q₂),
        ← Category.assoc, leftUnitor_naturality, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc (writeQ (C := QSys) q none ⊗ₘ ((λ_ Q₁).inv ≫ f ≫ k))
        = (𝟙 (𝟙_ QSys) ⊗ₘ ((λ_ Q₁).inv ≫ f ≫ (λ_ Q₂).hom)) ≫
            (writeQ (C := QSys) q none ⊗ₘ ((λ_ Q₂).inv ≫ k)) := by
          rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
            Category.assoc, Iso.hom_inv_id_assoc]
      _ = f ≫ (writeQ (C := QSys) q none ⊗ₘ ((λ_ Q₂).inv ≫ k)) := by rw [h1]
  have hmeas : ∀ {Q₁ R : QSys} {X : Type} [CanHold QSys X]
      (measM : 𝟙_ QSys ⊗ Q₁ ⟶ 𝟙_ QSys ⊗ AC.reg QSys X ⊗ R)
      (cont : X → (𝟙_ QSys ⊗ R ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))),
      (writeQ (C := QSys) q none ⊗ₘ
        ((λ_ Q₁).inv ≫ AC.Register.case (L := 𝟙_ QSys) (R := R) measM cont)) =
      AC.Register.case (L := 𝟙_ QSys) (R := R) measM
        (fun x => writeQ (C := QSys) q none ⊗ₘ ((λ_ R).inv ≫ cont x)) := by
    intro Q₁ R X _ measM cont
    calc (writeQ (C := QSys) q none ⊗ₘ
          ((λ_ Q₁).inv ≫ AC.Register.case (L := 𝟙_ QSys) (R := R) measM cont))
        = (λ_ (𝟙_ QSys ⊗ Q₁)).inv ≫
          (𝟙_ QSys ◁ AC.Register.case (L := 𝟙_ QSys) (R := R) measM cont) ≫
          (writeQ (C := QSys) q none ▷ (AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) := by
            rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
            congr 1; monoidal
      _ = AC.Register.case (L := 𝟙_ QSys) (R := R) measM
            (fun x => (λ_ (𝟙_ QSys ⊗ R)).inv ≫ (𝟙_ QSys ◁ cont x) ≫
              (writeQ (C := QSys) q none ▷ (AC.reg QSys (RunState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)))) := by
            rw [AC.Register.whiskerLeft_case, AC.Register.case_comp, AC.Register.comp_case]
            rw [AC.Register.case_iso_left (e := λ_ (𝟙_ QSys))]
            have hm : ((λ_ (𝟙_ QSys ⊗ Q₁)).inv ≫
                (𝟙_ QSys ◁ measM) ≫
                (α_ (𝟙_ QSys) (𝟙_ QSys) (AC.reg QSys X ⊗ R)).inv) ≫
                ((λ_ (𝟙_ QSys)).hom ▷ (AC.reg QSys X ⊗ R)) = measM := by
              rw [← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc, Category.assoc]
              have : (λ_ (𝟙_ QSys ⊗ AC.reg QSys X ⊗ R)).inv ≫
                  (α_ (𝟙_ QSys) (𝟙_ QSys) (AC.reg QSys X ⊗ R)).inv ≫
                  ((λ_ (𝟙_ QSys)).hom ▷ (AC.reg QSys X ⊗ R)) = 𝟙 _ := by monoidal
              rw [this, Category.comp_id]
            rw [hm]
            refine congrArg (AC.Register.case measM) (funext fun x => ?_)
            simp only [← Category.assoc]; congr 2; monoidal
      _ = AC.Register.case (L := 𝟙_ QSys) (R := R) measM
            (fun x => writeQ (C := QSys) q none ⊗ₘ ((λ_ R).inv ≫ cont x)) := by
            refine congrArg (AC.Register.case measM) (funext fun x => ?_)
            rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
            congr 1; monoidal
  dsimp only [mapBufToRun, bufCatchup]
  cases hna : (b.newStartA && !b.run.aliceSent) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs
  all_goals
    try (simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure];
         rw [comp_sample_hom, tensorHom_sample_right, sample_comp_hom];
         refine congrArg (ACLang.sample _) (funext fun ba => ?_);
         rw [hsplit, Category.assoc, hmeas, AC.Register.case_comp];
         refine congrArg (fun g => prepHonestQ n ≫ AC.Register.case _ g) (funext fun x' => ?_);
         rw [hmeas, AC.Register.case_comp];
         refine congrArg (AC.Register.case _) (funext fun y' => ?_);
         rw [hsplit, Category.assoc, Iso.inv_hom_id_assoc])
  all_goals
    try (cases b.run.announced with
         | none =>
           simp only [HProg.eval_pure, Iso.inv_hom_id_assoc]
         | some p =>
           rcases p with ⟨b0, a0⟩
           simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure]
           rw [hsplit, Category.assoc, hmeas, AC.Register.case_comp]
           refine congrArg (fun g => prepAdvQ n _ _ b0 a0 ≫ AC.Register.case _ g) (funext fun x' => ?_)
           rw [hmeas, AC.Register.case_comp]
           refine congrArg (AC.Register.case _) (funext fun y' => ?_)
           rw [hsplit, Category.assoc, Iso.inv_hom_id_assoc])
  all_goals
    try simp only [HProg.eval_pure, Iso.inv_hom_id_assoc]

private def defaultBufState (n m k ℓ t : ℕ) : BufState n m k ℓ t :=
  ⟨{ x := zeroBits n, θ := zeroBits n, π := Classical.ofNonempty,
     pa := Classical.ofNonempty, au := Classical.ofNonempty, θ' := zeroBits n,
     y := zeroBits n, kIdeal := zeroBits ℓ,
     aliceSent := false, sentB := false, takenA := false, takenB := false,
     passArmed := false, announced := none, measured := false,
     baDelivered := false, answered := false, abDelivered := false,
     judged := false, vbDelivered := false },
   false, false, false, false, false, false⟩

set_option maxHeartbeats 800000 in
/-- Exact `0`-error simulation `MDIRunIdealBuf ⟶ MDIRunBoth .ideal`. -/
def bufToRunHomOn (n m k ℓ t : ℕ) :
    AC.Resource.HomOn (MDIRunIdealBuf n m k ℓ t).res (MDIRunBoth .ideal n m k ℓ t).res :=
  HSystem.hom_of_inv_both (MDIRunIdealBuf n m k ℓ t) (MDIRunBoth .ideal n m k ℓ t)
    bufInv (defaultBufState n m k ℓ t) (by simp [defaultBufState, bufInv, runInv])
    (mapBufToRun n m k ℓ t)
    (bufInv_init n m k ℓ t)
    (by
      dsimp only [MDIRunIdealBuf, MDIRunBoth, bufInit, runInit, HSystem.initM]
      hprog_simp [mapBufToRun_clean])
    (fun j q b hb => ⟨bufInv_step n m k ℓ t j q b hb, by
      letI := (PostI n m k ℓ t).canQ j
      letI := (PostI n m k ℓ t).canA j
      have hstep : ∀ r,
          (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn j) ⊗ₘ writeP (C := QSys) r (Qubits n ⊗ Qubits n)) ≫
            (MDIRunBoth .ideal n m k ℓ t).stepM j =
          ((MDIRunBoth .ideal n m k ℓ t).handle j q r).eval
            (fun res => writeQ (C := QSys) res.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ
              writeP (C := QSys) res.2 (Qubits n ⊗ Qubits n)) := fun r =>
        (MDIRunBoth .ideal n m k ℓ t).step_written j q r
      rcases j with (a | bPort) | e
      · -- Alice ports (`A.Start`, `A.Get`)
        cases a
        · -- `A.Start`
          cases q
          rw [eval_bufCatchup_tensor () b ((MDIRunBoth .ideal n m k ℓ t).stepM (.inl (.inl .Start)))]
          simp only [hstep]
          rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB,
            passArmed, announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
            stA, stB, nSA, nGA, nSB, nGB⟩
          dsimp only [bufInv] at hb
          rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
          dsimp only [runInv] at hrun
          rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
          dsimp only [MDIRunIdealBuf, bufHandle, MDIRunBoth, runBothHandle]
          simp only [HProg.eval_pure]
          rw [show (writeQ (C := QSys) () none ⊗ₘ mapBufToRun n m k ℓ t _) =
              (writeQ (C := QSys) () none ⊗ₘ mapBufToRun n m k ℓ t _) ≫ 𝟙 _ from (Category.comp_id _).symm]
          rw [eval_bufCatchup_tensor]
          simp only [Category.comp_id]
          dsimp only [bufCatchup, bufFinish]
          cases aliceSent <;> cases nSA <;> cases nSB <;> cases measured <;>
            simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
              Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          all_goals
            try (by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
                 · simp only [hHon, ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas,
                     HProg.eval_pure]
                   try (have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
                        have hab0 : abDelivered = false := by
                          cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
                        simp only [hba0, hab0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
                 · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
                   cases announced <;>
                     (simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure];
                      try (have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
                           have hab0 : abDelivered = false := by
                             cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
                           simp only [hba0, hab0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])))
          all_goals
            try (have hpF : passArmed = false := by cases passArmed; rfl; cases hpA rfl
                 subst hpF
                 simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                 cases announced <;>
                   (simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure];
                    try (have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
                         have hab0 : abDelivered = false := by
                           cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
                         simp only [hba0, hab0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])))
          all_goals
            try (simp only [HProg.eval_pure];
                 cases nGA <;> cases baDelivered <;> cases answered <;> cases nGB <;> cases abDelivered <;> cases judged <;>
                   simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                     Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte])
        · -- `A.Get`
          cases q
          rw [eval_bufCatchup_tensor () b ((MDIRunBoth .ideal n m k ℓ t).stepM (.inl (.inl .Get)))]
          simp only [hstep]
          rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB,
            passArmed, announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
            stA, stB, nSA, nGA, nSB, nGB⟩
          dsimp only [bufInv] at hb
          rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
          dsimp only [runInv] at hrun
          rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
          dsimp only [MDIRunIdealBuf, bufHandle, MDIRunBoth, runBothHandle]
          cases stA
          · have ha0 : aliceSent = false := by cases aliceSent; rfl; simp at hstA
            have hn0 : nSA = false := by cases nSA; rfl; simp at hstA
            have hnGA0 : nGA = false := by cases nGA; rfl; cases hnGA rfl
            subst ha0; subst hn0; subst hnGA0
            have han0 : answered = false := by cases answered; rfl; cases (hanAB rfl).1
            have hab0 : abDelivered = false := by cases abDelivered; rfl; cases han0.symm.trans (habAn rfl)
            subst han0; subst hab0
            simp only [Bool.not_false, ↓reduceIte, HProg.eval_pure]
            rw [show (writeQ (C := QSys) none none ⊗ₘ mapBufToRun n m k ℓ t _) =
                (writeQ (C := QSys) none none ⊗ₘ mapBufToRun n m k ℓ t _) ≫ 𝟙 _ from (Category.comp_id _).symm]
            rw [eval_bufCatchup_tensor]
            simp only [Category.comp_id]
            dsimp only [bufCatchup, bufFinish]
            cases nSB <;> cases measured <;>
              simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            all_goals
              try (have hpF : passArmed = false := by cases passArmed; rfl; cases hpA rfl
                   subst hpF
                   simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                   cases announced <;>
                     simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                       Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
            all_goals
              try (simp only [HProg.eval_pure, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            rw [show (writeQ (C := QSys) _ none ⊗ₘ mapBufToRun n m k ℓ t _) =
                (writeQ (C := QSys) _ none ⊗ₘ mapBufToRun n m k ℓ t _) ≫ 𝟙 _ from (Category.comp_id _).symm]
            rw [eval_bufCatchup_tensor]
            simp only [Category.comp_id]
            dsimp only [bufCatchup, bufFinish]
            cases aliceSent <;> cases nSA <;> try (simp at hstA; done)
            all_goals
              simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              cases measured
              · have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
                have hab0 : abDelivered = false := by
                  cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
                have hvb0 : vbDelivered = false := by
                  cases vbDelivered; rfl; exact Bool.noConfusion (hjdMAb (hvbJ rfl)).1
                subst hba0; subst hab0; subst hvb0
                cases nSB
                · simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
                · simp only [Bool.true_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
                  · simp only [hHon, ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                      Bool.and_false, Bool.false_and, Bool.false_eq_true]
                  · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
                    cases announced <;> simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              · cases baDelivered <;> cases answered <;> cases nGA <;> cases vbDelivered <;>
                  cases abDelivered <;> cases judged <;> cases nGB <;>
                  (try simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                    HProg.eval_pure, RunState.aKey, RunState.pass, RunState.finish, RunState.msg]) <;>
                  (try (exfalso; exact Bool.noConfusion (hvbJ rfl))) <;>
                  (try (exfalso; exact Bool.noConfusion (hjdMAb rfl).2)) <;>
                  (try (exfalso; exact Bool.noConfusion (habAn rfl))) <;>
                  (try (exfalso; exact Bool.noConfusion (hanAB rfl).2)) <;>
                  (try (exfalso; exact Bool.noConfusion (hanAB rfl).1)) <;>
                  (try (exfalso; exact Bool.noConfusion (hbaM rfl)))
      · -- Bob ports (`B.Start`, `B.Get`)
        cases bPort
        · -- `B.Start`
          cases q
          rw [eval_bufCatchup_tensor () b ((MDIRunBoth .ideal n m k ℓ t).stepM (.inl (.inr .Start)))]
          simp only [hstep]
          rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB,
            passArmed, announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
            stA, stB, nSA, nGA, nSB, nGB⟩
          dsimp only [bufInv] at hb
          rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
          dsimp only [runInv] at hrun
          rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
          dsimp only [MDIRunIdealBuf, bufHandle, MDIRunBoth, runBothHandle]
          simp only [HProg.eval_pure]
          rw [show (writeQ (C := QSys) () none ⊗ₘ mapBufToRun n m k ℓ t _) =
              (writeQ (C := QSys) () none ⊗ₘ mapBufToRun n m k ℓ t _) ≫ 𝟙 _ from (Category.comp_id _).symm]
          rw [eval_bufCatchup_tensor]
          simp only [Category.comp_id]
          dsimp only [bufCatchup, bufFinish]
          cases aliceSent <;> cases nSA <;>
            simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
              Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          all_goals
            cases measured
            · have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
              have hab0 : abDelivered = false := by
                cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
              subst hba0; subst hab0
              cases nSB
              · simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
                by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
                · simp only [hHon, ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                    Bool.and_false, Bool.false_and, Bool.false_eq_true]
                · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
                  cases announced <;> simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              · simp only [Bool.true_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
                · simp only [hHon, ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas,
                    HProg.eval_pure, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true]
                · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
                  cases announced with
                  | none =>
                    have hpF : (passArmed && Option.isNone (none : Option (Bits n × Bits n)) &&
                        (!true || !takenB)) = false := by
                      cases passArmed <;> cases sentB <;> cases takenB <;> simp_all
                    simp only [hpF, Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
                      ↓reduceIte, HProg.eval_pure]
                  | some p =>
                    rcases p with ⟨b0, a0⟩
                    simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                      Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            · have hsT : sentB = true := hmsS rfl
              subst hsT
              simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
              cases nGA <;> cases baDelivered <;> cases answered <;> cases nGB <;> cases abDelivered <;> cases judged <;>
                simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                  Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
        · -- `B.Get`
          cases q
          rw [eval_bufCatchup_tensor () b ((MDIRunBoth .ideal n m k ℓ t).stepM (.inl (.inr .Get)))]
          simp only [hstep]
          rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB,
            passArmed, announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
            stA, stB, nSA, nGA, nSB, nGB⟩
          dsimp only [bufInv] at hb
          rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
          dsimp only [runInv] at hrun
          rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
          dsimp only [MDIRunIdealBuf, bufHandle, MDIRunBoth, runBothHandle]
          cases stB
          · have hs0 : sentB = false := by cases sentB; rfl; simp at hstB
            have hn0 : nSB = false := by cases nSB; rfl; simp at hstB
            have hm0 : measured = false := by cases measured; rfl; cases hs0.symm.trans (hmsS rfl)
            subst hs0; subst hn0; subst hm0
            have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
            have hab0 : abDelivered = false := by
              cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
            subst hba0; subst hab0
            simp only [Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            rw [show (writeQ (C := QSys) none none ⊗ₘ mapBufToRun n m k ℓ t _) =
                (writeQ (C := QSys) none none ⊗ₘ mapBufToRun n m k ℓ t _) ≫ 𝟙 _ from (Category.comp_id _).symm]
            rw [eval_bufCatchup_tensor]
            simp only [Category.comp_id, bufCatchup, bufFinish, Bool.false_and, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            cases aliceSent <;> cases nSA <;>
              simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
            rw [show (writeQ (C := QSys) _ none ⊗ₘ mapBufToRun n m k ℓ t _) =
                (writeQ (C := QSys) _ none ⊗ₘ mapBufToRun n m k ℓ t _) ≫ 𝟙 _ from (Category.comp_id _).symm]
            rw [eval_bufCatchup_tensor]
            simp only [Category.comp_id]
            dsimp only [bufCatchup, bufFinish]
            cases aliceSent <;> cases nSA <;>
              simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            all_goals
              cases measured
              · have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
                have hab0 : abDelivered = false := by
                  cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
                subst hba0; subst hab0
                cases nSB
                · have hsT : sentB = true := by cases sentB; simp at hstB; rfl
                  subst hsT
                  simp only [Bool.false_and, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
                · simp only [Bool.true_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
                  · simp only [hHon, ↓reduceIte, HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                      Bool.and_false, Bool.false_and, Bool.false_eq_true]
                  · simp only [hHon, Bool.false_eq_true, ↓reduceIte]
                    cases announced <;> simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
                      Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              · have hsT : sentB = true := hmsS rfl
                subst hsT
                cases abDelivered <;> cases judged <;> cases nGB <;>
                  cases baDelivered <;> cases answered <;> cases nGA <;>
                  (try simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                    HProg.eval_pure, RunState.bKey, RunState.pass, RunState.finish, RunState.msg]) <;>
                  (try rfl) <;>
                  (try (exfalso; exact Bool.noConfusion (hvbJ rfl))) <;>
                  (try (exfalso; exact Bool.noConfusion (hjdMAb rfl).2)) <;>
                  (try (exfalso; exact Bool.noConfusion (habAn rfl))) <;>
                  (try (exfalso; exact Bool.noConfusion (hanAB rfl).2)) <;>
                  (try (exfalso; exact Bool.noConfusion (hanAB rfl).1)) <;>
                  (try (exfalso; exact Bool.noConfusion (hbaM rfl)))
      · -- Adversarial ports (`EPost`): literally `HProg.eval_bind`!
        rcases e with em | eab | eba | evb
        · cases em <;>
            (dsimp only [MDIRunIdealBuf, bufHandle] at *;
             rw [eval_bufCatchup_tensor];
             simp only [HProg.eval_bind, HProg.eval_pure, mapBufToRun_clean, hstep])
        · cases eab <;>
            (dsimp only [MDIRunIdealBuf, bufHandle] at *;
             rw [eval_bufCatchup_tensor];
             simp only [HProg.eval_bind, HProg.eval_pure, mapBufToRun_clean, hstep])
        · cases eba <;>
            (dsimp only [MDIRunIdealBuf, bufHandle] at *;
             rw [eval_bufCatchup_tensor];
             simp only [HProg.eval_bind, HProg.eval_pure, mapBufToRun_clean, hstep])
        · cases evb <;>
            (dsimp only [MDIRunIdealBuf, bufHandle] at *;
             rw [eval_bufCatchup_tensor];
             simp only [HProg.eval_bind, HProg.eval_pure, mapBufToRun_clean, hstep])⟩)

/-! ## Hop 1: Exact `0`-error simulation `MDIRunIdealBuf ⟶ idealSys` -/

/-- The unique state morphism `𝟙_ QSys ⟶ (idealSys n m k ℓ t).Q`. -/
private def idealUnit (n m k ℓ t : ℕ) : 𝟙_ QSys ⟶ (idealSys n m k ℓ t).Q :=
  (λ_ (𝟙_ QSys)).inv ≫
    (𝟙 (𝟙_ QSys) ⊗ₘ
      ((λ_ (𝟙_ QSys)).inv ≫
        (((λ_ (𝟙_ QSys)).inv ≫
            (((λ_ (𝟙_ QSys)).inv ≫ ((λ_ (𝟙_ QSys)).inv ⊗ₘ 𝟙 (𝟙_ QSys))) ⊗ₘ 𝟙 (𝟙_ QSys))) ⊗ₘ
          𝟙 (𝟙_ QSys))))

private class IsUnitObj (Q : QSys) where
  iso : Q ≅ 𝟙_ QSys

private instance : IsUnitObj (𝟙_ QSys) := ⟨Iso.refl _⟩
private instance {A B : QSys} [IsUnitObj A] [IsUnitObj B] : IsUnitObj (A ⊗ B) :=
  ⟨(MonoidalCategory.tensorIso IsUnitObj.iso IsUnitObj.iso).trans (λ_ _)⟩

private theorem idealQ_unique {n m k ℓ t : ℕ} {X : QSys}
    (f g : X ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q) : f = g := by
  let iso : 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ≅ 𝟙_ QSys := IsUnitObj.iso
  exact (cancel_mono iso.hom).mp ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)

private theorem case_eq_of_isos {X : Type} [CanHold QSys X] {A L R D : QSys}
    [IsUnitObj L] [IsUnitObj R]
    (m₁ : A ⟶ 𝟙_ QSys ⊗ AC.reg QSys X ⊗ 𝟙_ QSys)
    (m₂ : A ⟶ L ⊗ AC.reg QSys X ⊗ R)
    (k₁ : X → (𝟙_ QSys ⊗ 𝟙_ QSys ⟶ D)) (k₂ : X → (L ⊗ R ⟶ D))
    (hm : m₂ ≫ (IsUnitObj.iso.hom ⊗ₘ (AC.reg QSys X ◁ IsUnitObj.iso.hom)) = m₁)
    (hk : ∀ x, (IsUnitObj.iso.inv ⊗ₘ IsUnitObj.iso.inv) ≫ k₂ x = k₁ x) :
    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys) m₁ k₁ =
    AC.Register.case (L := L) (R := R) m₂ k₂ := by
  rw [AC.Register.case_iso_left m₂ (IsUnitObj.iso (Q := L)),
      AC.Register.case_iso_right _ (IsUnitObj.iso (Q := R))]
  have h1 : (m₂ ≫ (IsUnitObj.iso.hom ▷ (AC.reg QSys X ⊗ R))) ≫
      (𝟙_ QSys ◁ (AC.reg QSys X ◁ IsUnitObj.iso.hom)) = m₁ := by
    rw [Category.assoc, ← MonoidalCategory.tensorHom_def, hm]
  rw [h1]
  refine congrArg (AC.Register.case _) (funext fun x => ?_)
  rw [← hk x, MonoidalCategory.tensorHom_def', Category.assoc]

private theorem apply_step_written {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    (j : I.Port) (q : I.Q j) (s : R.S) {X : QSys} (pre : X ⟶ I.qInObj j ⊗ R.Q) :
    letI := I.canQ j
    letI := I.canA j
    pre ≫ (writeQ (C := QSys) q (I.qIn j) ⊗ₘ writeP (C := QSys) s R.Q) ≫ R.stepM j =
    pre ≫ (R.handle j q s).eval
      (fun r => writeQ (C := QSys) r.1 (I.qOut j) ⊗ₘ writeP (C := QSys) r.2 R.Q) := by
  let _ := I.canQ j
  let _ := I.canA j
  rw [R.step_written j q s]

/-- Construct the `(idealSys n m k ℓ t).S` state corresponding to `b : BufState` and outcomes `(x, y)`. -/
def mkIdealState {n m k ℓ t : ℕ} (b : BufState n m k ℓ t) (x y : Bits n) :
    (idealSys n m k ℓ t).S :=
  let s := b.run
  let yOrig : Bits n :=
    match s.announced with
    | some (b0, a0) => if s.measured then mdiFlip y s.θ' b0 a0 else y
    | none => y
  let msg := aliceMsg x s.θ s.π s.pa s.au s.θ'
  let pass := (bobFinish (ℓ := ℓ) y s.θ' msg).1
  let simS : post_secure.sim.State n m k ℓ t :=
    { x := x, θ := s.θ, π := s.π, pa := s.pa, au := s.au, y := yOrig, θ' := s.θ',
      yCorr := if s.measured then y else zeroBits n,
      fl := { aliceSent := s.aliceSent, sentB := s.sentB, measured := s.measured,
              baDone := s.baDelivered, answered := s.answered, abDone := s.abDelivered,
              judged := s.judged, toAlice := s.vbDelivered, toBob := s.abDelivered } }
  let vbS : Option Bool × Bool := (if s.judged then some pass else none, s.vbDelivered)
  let baS : Option (BobMsg n) × Bool := (if s.measured then some s.θ' else none, s.baDelivered)
  let abS : Option (AliceMsg n m k ℓ t) × Bool := (if s.answered then some msg else none, s.abDelivered)
  let mmS : MDI_MEAS.State n :=
    { prepA := if s.aliceSent then some (x, s.θ) else none,
      prepB := if s.sentB then some (yOrig, s.θ') else none,
      takenA := s.takenA, takenB := s.takenB,
      passArmed := s.passArmed, announced := s.announced }
  let keyS : KeyAbortState (Bits ℓ) :=
    { key := s.kIdeal, startedA := b.startedA, startedB := b.startedB,
      forA := if s.vbDelivered then some pass else none,
      forB := if s.abDelivered then some pass else none,
      newStartA := b.newStartA, newGetA := b.newGetA,
      newStartB := b.newStartB, newGetB := b.newGetB }
  (simS, ((((vbS, baS), abS), mmS), keyS))

/-- Quantum-to-classical simulation map `MDIRunIdealBuf ⟶ idealSys`. -/
def mapBufToIdeal (n m k ℓ t : ℕ) (b : BufState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q :=
  if b.run.measured then
    AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t ≫
      writeP (C := QSys) (mkIdealState b b.run.x b.run.y) (idealSys n m k ℓ t).Q
  else
    measOrSample2 b.run.takenA b.run.takenB b.run.θ b.run.θ' (fun x y =>
      idealUnit n m k ℓ t ≫ writeP (C := QSys) (mkIdealState b x y) (idealSys n m k ℓ t).Q)

private theorem measOrSample1_comp {n : ℕ} {D D' : QSys} (taken : Bool) (θ : Bits n)
    (k : Bits n → (𝟙_ QSys ⟶ D)) (g : D ⟶ D') :
    measOrSample1 taken θ (fun y => k y ≫ g) = measOrSample1 taken θ k ≫ g := by
  let _ := D.fintype; let _ := D.decEq; let _ := D'.fintype; let _ := D'.decEq
  apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
  refine mm_ext fun a₁ a₂ => ?_
  cases taken
  · simp only [measOrSample1, Bool.false_eq_true, ↓reduceIte, QSys.mm_comp, LinearMap.comp_apply,
      QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
  · simp only [measOrSample1, ↓reduceIte, QSys.mm_comp, LinearMap.comp_apply,
      QSys.register_case, QSys.mm_case, QSys.caseMap, LinearMap.sum_apply, map_sum]

private theorem measOrSample2_comp {n : ℕ} {D D' : QSys} (takenA takenB : Bool) (θ θ' : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) (g : D ⟶ D') :
    measOrSample2 takenA takenB θ θ' (fun x y => k x y ≫ g) =
    measOrSample2 takenA takenB θ θ' k ≫ g := by
  let _ := D.fintype; let _ := D.decEq; let _ := D'.fintype; let _ := D'.decEq
  cases takenA
  · simp only [measOrSample2, Bool.false_eq_true, ↓reduceIte, Category.assoc]
    congr 1
    apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
    refine mm_ext fun ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ => ?_
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.mm_sample, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := congrArg (fun f => QSys.mm f (Matrix.single b₁ b₂ 1))
      (measOrSample1_comp takenB θ' (k x) g)
    simpa [QSys.mm_comp, LinearMap.comp_apply, qroute_simps] using h1
  · simp only [measOrSample2, ↓reduceIte, AC.Register.case_comp]
    refine congrArg (AC.Register.case _) (funext fun x => ?_)
    rw [Category.assoc, ← measOrSample1_comp]

private theorem measOrSample2_congr {n : ℕ} {D : QSys} {takenA takenB : Bool} {θ θ' : Bits n}
    {k₁ k₂ : Bits n → Bits n → (𝟙_ QSys ⟶ D)} (h : ∀ x y, k₁ x y = k₂ x y) :
    measOrSample2 takenA takenB θ θ' k₁ = measOrSample2 takenA takenB θ θ' k₂ := by
  have : k₁ = k₂ := funext fun x => funext fun y => h x y
  rw [this]

private theorem tensor_writeQ_measOrSample2 {n : ℕ} {A : Type} [CanHold QSys A] {D : QSys}
    (a : A) (takenA takenB : Bool) (θ θ' : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) :
    (writeQ (C := QSys) a none ⊗ₘ measOrSample2 takenA takenB θ θ' k) =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 takenA takenB θ θ' (fun x y => (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) a none ⊗ₘ k x y)) := by
  rw [MonoidalCategory.tensorHom_def']
  have h1 : (𝟙_ QSys ◁ measOrSample2 takenA takenB θ θ' k) =
      (λ_ (Qubits n ⊗ Qubits n)).hom ≫ measOrSample2 takenA takenB θ θ' k ≫ (λ_ D).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact leftUnitor_naturality _
  rw [h1, Category.assoc, Category.assoc, ← measOrSample2_comp]
  refine congrArg _ (measOrSample2_congr fun x y => ?_)
  rw [MonoidalCategory.tensorHom_def', ← leftUnitor_inv_naturality_assoc]

private theorem mapBufToIdeal_rhs_unmeas {n m k ℓ t : ℕ} {Q : Type} [CanHold QSys Q] {D : QSys}
    (q : Q) (b : BufState n m k ℓ t) (hm : b.run.measured = false)
    (step : packQ (C := QSys) Q none ⊗ AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q ⟶ D) :
    (writeQ (C := QSys) q none ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫ step =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 b.run.takenA b.run.takenB b.run.θ b.run.θ' (fun x y =>
        ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b x y) (idealSys n m k ℓ t).Q) ≫
        step) := by
  have hfac : ∀ x y,
      (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) q none ⊗ₘ
        (idealUnit n m k ℓ t ≫ writeP (C := QSys) (mkIdealState b x y) (idealSys n m k ℓ t).Q)) =
      ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b x y) (idealSys n m k ℓ t).Q) := by
    intro x y
    rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      ← MonoidalCategory.unitors_inv_equal]
  simp only [mapBufToIdeal, hm, Bool.false_eq_true, ↓reduceIte]
  rw [tensor_writeQ_measOrSample2, Category.assoc, ← measOrSample2_comp]
  refine congrArg _ (measOrSample2_congr fun x y => ?_)
  rw [hfac x y, Category.assoc]

private theorem mapBufToIdeal_rhs_meas {n m k ℓ t : ℕ} {Q : Type} [CanHold QSys Q] {D : QSys}
    (q : Q) (b : BufState n m k ℓ t) (hm : b.run.measured = true)
    (step : packQ (C := QSys) Q none ⊗ AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q ⟶ D) :
    (writeQ (C := QSys) q none ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫ step =
    ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) ≫
      (ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
      (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b b.run.x b.run.y) (idealSys n m k ℓ t).Q) ≫
      step := by
  simp only [mapBufToIdeal, hm, ↓reduceIte, ← Category.assoc]
  congr 1
  qroute

private theorem eq_of_idealQ_prefix {n m k ℓ t : ℕ} {X : QSys} {A : Type} [CanHold QSys A]
    (p₁ p₂ : X ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q)
    (a₁ a₂ : A) (st₁ st₂ : (idealSys n m k ℓ t).S) (ha : a₁ = a₂) (hs : st₁ = st₂) :
    p₁ ≫ (writeQ (C := QSys) a₁ none ⊗ₘ writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q) =
    p₂ ≫ (writeQ (C := QSys) a₂ none ⊗ₘ writeP (C := QSys) st₂ (idealSys n m k ℓ t).Q) := by
  subst ha; subst hs; rw [idealQ_unique p₁ p₂]

private theorem eq_ideal_unmeas_any {n m k ℓ t : ℕ} {A : Type} [CanHold QSys A]
    (p₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q)
    (a₁ a₂ : A) (st₁ st₂ : (idealSys n m k ℓ t).S) (ha : a₁ = a₂) (hs : st₁ = st₂) :
    (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) a₁ none ⊗ₘ
      (idealUnit n m k ℓ t ≫ writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q)) =
    p₂ ≫ (writeQ (C := QSys) a₂ none ⊗ₘ writeP (C := QSys) st₂ (idealSys n m k ℓ t).Q) := by
  rw [show (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) a₁ none ⊗ₘ
        (idealUnit n m k ℓ t ≫ writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q)) =
      ((λ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) a₁ none ⊗ₘ writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q) from by
    rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]]
  exact eq_of_idealQ_prefix _ p₂ a₁ a₂ st₁ st₂ ha hs

private theorem eq_ideal_meas_any {n m k ℓ t : ℕ} {A : Type} [CanHold QSys A]
    (p₂ : 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q)
    (a₁ a₂ : A) (st₁ st₂ : (idealSys n m k ℓ t).S) (ha : a₁ = a₂) (hs : st₁ = st₂) :
    (writeQ (C := QSys) a₁ none ⊗ₘ
      (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t ≫
        writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q)) =
    p₂ ≫ (writeQ (C := QSys) a₂ none ⊗ₘ writeP (C := QSys) st₂ (idealSys n m k ℓ t).Q) := by
  rw [show (writeQ (C := QSys) a₁ none ⊗ₘ
        (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t ≫
          writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q)) =
      (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) a₁ none ⊗ₘ writeP (C := QSys) st₁ (idealSys n m k ℓ t).Q) from by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]]
  exact eq_of_idealQ_prefix _ p₂ a₁ a₂ st₁ st₂ ha hs

/-- Fast structural unfolding of `idealSys` without unfolding `QIface` port types. -/
local macro "dsimp_ideal" : tactic =>
  `(tactic| dsimp only [MDIRunIdealBuf, bufHandle, runBothHandle, idealSys, idealBase,
    assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel, HSystem.par,
    keyAbortFlatHsys, auth1Hsys, auth1BAHsys, post_secure.sim.hsys, MDI_MEAS.hsys,
    idealBaseRel, qMid])

/-- Fast evaluation of `HProg.interp`/`HProg.eval` on `idealSys` with extra simp lemmas. -/
local macro "eval_ideal" "[" lems:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind,
      HProg.eval_map, HProg.eval_bind, HProg.eval_pure, HProg.eval_meas, HProg.eval_draw,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some,
      Option.or_none, Option.none_or, Option.some_or, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte, $lems,*]
    try dsimp only [PostI, KeyH, KeyA, KeyB, EPost, QIface.qOut, QIface.qIn, QIface.sum, QIface.ofCIface]))

/-- Init simulation `MDIRunIdealBuf ⟶ idealSys`. -/
private theorem idealSim_init (n m k ℓ t : ℕ) :
    ((MDIRunIdealBuf n m k ℓ t).init.eval (fun b => mapBufToIdeal n m k ℓ t b)) =
    (idealSys n m k ℓ t).init.eval (fun s => writeP (C := QSys) s (idealSys n m k ℓ t).Q) := by
  dsimp only [MDIRunIdealBuf, bufInit, runInit, idealSys, idealBase, assumpSys, abBaVbSys, baVbSys,
    HSystem.besideR, HSystem.relabel, HSystem.par, keyAbortFlatHsys, auth1Hsys, auth1BAHsys,
    post_secure.sim.hsys, MDI_MEAS.hsys]
  hprog_simp [mapBufToIdeal, mkIdealState, measOrSample2, measOrSample1,
    MDI_MEAS.init.eq_def, post_secure.sim.init.eq_def]
  have hvac : ∀ {D : QSys} (f : 𝟙_ QSys ⟶ D),
      (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n) ≫
        (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫
          AC.Affine.discard (Qubits n) ≫ f = f := fun f => by qroute
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; arg 2; ext θ'; arg 2; ext kI
    arg 2; ext x; arg 2; ext y
    rw [hvac]
  -- Move `x` to the front: `(θ, π, pa, au, θ', kI, x, y)` → `(x, θ, π, pa, au, y, θ', kI)`
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; arg 2; ext θ'
    rw [ACMDIQKD.PostRun.sample_comm (X := Bits ℓ) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au
    rw [ACMDIQKD.PostRun.sample_comm (X := Bits n) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa
    rw [ACMDIQKD.PostRun.sample_comm (X := Seed m t) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π
    rw [ACMDIQKD.PostRun.sample_comm (X := Seed m ℓ) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ
    rw [ACMDIQKD.PostRun.sample_comm (X := TestSet m k) (Y := Bits n)]
  rw [ACMDIQKD.PostRun.sample_comm (X := Bits n) (Y := Bits n)]
  -- Move `y` past `kI` and `θ'`: `(x, θ, π, pa, au, θ', kI, y)` → `(x, θ, π, pa, au, y, θ', kI)`
  conv_lhs =>
    arg 2; ext x; arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; arg 2; ext θ'
    rw [ACMDIQKD.PostRun.sample_comm (X := Bits ℓ) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext x; arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au
    rw [ACMDIQKD.PostRun.sample_comm (X := Bits n) (Y := Bits n)]
  refine congrArg (ACLang.sample _) (funext fun x =>
    congrArg (ACLang.sample _) (funext fun θ =>
    congrArg (ACLang.sample _) (funext fun π =>
    congrArg (ACLang.sample _) (funext fun pa =>
    congrArg (ACLang.sample _) (funext fun au =>
    congrArg (ACLang.sample _) (funext fun y =>
    congrArg (ACLang.sample _) (funext fun θ' =>
    congrArg (ACLang.sample _) (funext fun kI => ?_))))))))
  have hu : ∀ (p₁ p₂ : 𝟙_ QSys ⟶ (idealSys n m k ℓ t).Q), p₁ = p₂ := fun p₁ p₂ => by
    let iso : (idealSys n m k ℓ t).Q ≅ 𝟙_ QSys := IsUnitObj.iso
    exact (cancel_mono iso.hom).mp ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)
  simp only [← Category.assoc]
  rw [hu (idealUnit n m k ℓ t) _]

set_option maxHeartbeats 800000 in
/-- Step simulation for honest ports (`A.Start`, `A.Get`, `B.Start`, `B.Get`):
purely classical `KEY_ABORT` buffer updates on both sides. -/
private theorem idealSim_port_H (n m k ℓ t : ℕ)
    (h : (KeyH ℓ).Port) (q : (PostI n m k ℓ t).Q (.inl h))
    (b : BufState n m k ℓ t) (hb : bufInv b) :
    letI := (PostI n m k ℓ t).canQ (.inl h)
    letI := (PostI n m k ℓ t).canA (.inl h)
    ((MDIRunIdealBuf n m k ℓ t).handle (.inl h) q b).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inl h)) ⊗ₘ
        mapBufToIdeal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inl h)) ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫
      (idealSys n m k ℓ t).stepM (.inl h) := by
  let _ := (PostI n m k ℓ t).canQ (.inl h)
  let _ := (PostI n m k ℓ t).canA (.inl h)
  rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
    stA, stB, nSA, nGA, nSB, nGB⟩
  dsimp only [bufInv] at hb
  dsimp only at hb ⊢
  rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
  dsimp only [runInv] at hrun
  rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  rcases h with a | bPort
  · cases a
    · -- `A.Start`
      cases q; cases measured
      · rw [mapBufToIdeal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunIdealBuf, bufHandle]
        simp only [HProg.eval_pure, mapBufToIdeal, Bool.false_eq_true, ↓reduceIte]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inl .Start)) _ _ _).symm
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · rw [mapBufToIdeal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inl .Start)) _ _ _).symm
        dsimp_ideal; eval_ideal [mapBufToIdeal, mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
    · -- `A.Get`
      cases q; cases measured
      · have hvb0 : vbDelivered = false := by
          cases vbDelivered; rfl; exact Bool.noConfusion (hjdMAb (hvbJ rfl)).1
        subst hvb0
        rw [mapBufToIdeal_rhs_unmeas _ _ rfl]
        cases stA <;>
          (dsimp only [MDIRunIdealBuf, bufHandle];
           simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
             HProg.eval_pure, mapBufToIdeal];
           rw [tensor_writeQ_measOrSample2];
           refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_);
           refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inl .Get)) _ _ _).symm;
           dsimp_ideal; eval_ideal [mkIdealState];
           simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl)
      · rw [mapBufToIdeal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inl .Get)) _ _ _).symm
        cases stA
        · dsimp_ideal; eval_ideal [mapBufToIdeal, mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
        · cases vbDelivered
          · dsimp_ideal; eval_ideal [mapBufToIdeal, mkIdealState]
            simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
          · dsimp_ideal
            eval_ideal [mapBufToIdeal, mkIdealState, RunState.pass, RunState.finish, RunState.msg]
            by_cases hok : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = true
            · simp only [hok, Bool.true_and, ↓reduceIte, ← Category.assoc]
              apply eq_ideal_meas_any; rfl; rfl
            · have hokF : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false :=
                Bool.eq_false_iff.mpr hok
              simp only [hokF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, ← Category.assoc]
              apply eq_ideal_meas_any; rfl; rfl
  · cases bPort
    · -- `B.Start`
      cases q; cases measured
      · rw [mapBufToIdeal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunIdealBuf, bufHandle]
        simp only [HProg.eval_pure, mapBufToIdeal, Bool.false_eq_true, ↓reduceIte]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inr .Start)) _ _ _).symm
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · rw [mapBufToIdeal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inr .Start)) _ _ _).symm
        dsimp_ideal; eval_ideal [mapBufToIdeal, mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
    · -- `B.Get`
      cases q; cases measured
      · have hab0 : abDelivered = false := by
          cases abDelivered; rfl; exact Bool.noConfusion (hbaM (hanAB (habAn rfl)).2)
        subst hab0
        rw [mapBufToIdeal_rhs_unmeas _ _ rfl]
        cases stB <;>
          (dsimp only [MDIRunIdealBuf, bufHandle];
           simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
             HProg.eval_pure, mapBufToIdeal];
           rw [tensor_writeQ_measOrSample2];
           refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_);
           refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inr .Get)) _ _ _).symm;
           dsimp_ideal; eval_ideal [mkIdealState];
           simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl)
      · rw [mapBufToIdeal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (idealSys n m k ℓ t) (.inl (.inr .Get)) _ _ _).symm
        cases stB
        · dsimp_ideal; eval_ideal [mapBufToIdeal, mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
        · cases abDelivered
          · dsimp_ideal; eval_ideal [mapBufToIdeal, mkIdealState]
            simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
          · dsimp_ideal
            eval_ideal [mapBufToIdeal, mkIdealState, RunState.pass, RunState.finish, RunState.msg]
            by_cases hok : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = true
            · simp only [hok, Bool.true_and, ↓reduceIte, ← Category.assoc]
              apply eq_ideal_meas_any; rfl; rfl
            · have hokF : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false :=
                Bool.eq_false_iff.mpr hok
              simp only [hokF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, ← Category.assoc]
              apply eq_ideal_meas_any; rfl; rfl

set_option maxHeartbeats 2400000 in
/-- Auxiliary lemma for the `announced = none` branch of `idealSim_catchup`. -/
private theorem idealSim_catchup_none {n m k ℓ t : ℕ} {D : QSys}
    (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
    (θ' y : Bits n) (kIdeal : Bits ℓ)
    (aliceSent sentB takenA takenB passArmed : Bool)
    (stA stB nSA nGA nGB : Bool)
    (K_id : (idealSys n m k ℓ t).S → (𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D))
    (hHon : (passArmed && Option.isNone (none : Option (Bits n × Bits n)) && (!sentB || !takenB)) = false)
    (x₀ y₀ : Bits n) :
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    let evalCatchup (st : (idealSys n m k ℓ t).S) : 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D :=
      (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
        ((post_secure.sim.catchup n m k ℓ t st.1).interp R st.2).eval
          (fun st' => ((λ_ (𝟙_ QSys)).inv ▷ (idealBase n m k ℓ t).Q) ≫
            (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
            K_id st')
    ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
      K_id (mkIdealState ⟨
        { x, θ, π, pa, au, θ', y, kIdeal,
          aliceSent := if nSA && !aliceSent then true else aliceSent,
          sentB := true, takenA, takenB, passArmed,
          announced := none, measured := false, baDelivered := false, answered := false,
          abDelivered := false, judged := false, vbDelivered := false },
        stA, stB, false, false, false, false⟩ x₀ y₀) =
    ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
      evalCatchup (mkIdealState ⟨
        { x, θ, π, pa, au, θ', y, kIdeal,
          aliceSent, sentB, takenA, takenB, passArmed,
          announced := none, measured := false, baDelivered := false, answered := false,
          abDelivered := false, judged := false, vbDelivered := false },
        stA, stB, nSA, nGA, true, nGB⟩ x₀ y₀) := by
  intro R evalCatchup
  have hpre1 : ∀ (st : (idealSys n m k ℓ t).S)
      (p₁ p₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q),
      p₁ ≫ K_id st = p₂ ≫ K_id st := fun st p₁ p₂ => by rw [idealQ_unique p₁ p₂]
  cases sentB
  · cases passArmed
    · cases aliceSent <;> cases nSA <;>
        (dsimp only [evalCatchup, R]; dsimp_ideal;
         eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def,
           MDI_MEAS.handle_A_Prepare.eq_def, MDI_MEAS.handle_B_Prepare.eq_def];
         simp only [← Category.assoc]; apply hpre1)
    · exfalso; simp at hHon
  · cases passArmed <;> cases takenB <;>
      (try (exfalso; simp at hHon; done)) <;>
      (cases aliceSent <;> cases nSA <;>
        (dsimp only [evalCatchup, R]; dsimp_ideal;
         eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def,
           MDI_MEAS.handle_A_Prepare.eq_def, MDI_MEAS.handle_B_Poll.eq_def];
         simp only [← Category.assoc]; apply hpre1))

set_option maxHeartbeats 2400000 in
/-- Auxiliary lemma for the `announced = some (b0, a0)` branch of `idealSim_catchup`. -/
private theorem idealSim_catchup_adv {n m k ℓ t : ℕ} {D : QSys}
    (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
    (θ' y : Bits n) (kIdeal : Bits ℓ) (b0 a0 : Bits n)
    (aliceSent sentB takenA takenB : Bool)
    (stA stB nSA nGA nGB : Bool)
    (K_id : (idealSys n m k ℓ t).S → (𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D))
    (x₀ y₀ : Bits n) :
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    let evalCatchup (st : (idealSys n m k ℓ t).S) : 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D :=
      (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
        ((post_secure.sim.catchup n m k ℓ t st.1).interp R st.2).eval
          (fun st' => ((λ_ (𝟙_ QSys)).inv ▷ (idealBase n m k ℓ t).Q) ≫
            (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
            K_id st')
    ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
      K_id (mkIdealState ⟨
        { x := x₀, θ, π, pa, au, θ', y := mdiFlip y₀ θ' b0 a0, kIdeal,
          aliceSent := if nSA && !aliceSent then true else aliceSent,
          sentB := true, takenA, takenB, passArmed := false,
          announced := some (b0, a0), measured := true, baDelivered := false, answered := false,
          abDelivered := false, judged := false, vbDelivered := false },
        stA, stB, false, false, false, false⟩ x₀ (mdiFlip y₀ θ' b0 a0)) =
    ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
      evalCatchup (mkIdealState ⟨
        { x, θ, π, pa, au, θ', y, kIdeal,
          aliceSent, sentB, takenA, takenB, passArmed := false,
          announced := some (b0, a0), measured := false, baDelivered := false, answered := false,
          abDelivered := false, judged := false, vbDelivered := false },
        stA, stB, nSA, nGA, true, nGB⟩ x₀ y₀) := by
  intro R evalCatchup
  have hpre1 : ∀ (st : (idealSys n m k ℓ t).S)
      (p₁ p₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q),
      p₁ ≫ K_id st = p₂ ≫ K_id st := fun st p₁ p₂ => by rw [idealQ_unique p₁ p₂]
  cases sentB <;> cases aliceSent <;> cases nSA <;>
    (dsimp only [evalCatchup, R]; dsimp_ideal;
     eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def,
       MDI_MEAS.handle_A_Prepare.eq_def, MDI_MEAS.handle_B_Prepare.eq_def,
       MDI_MEAS.handle_B_Poll.eq_def, mdiFlip_mdiFlip];
     try simp only [← Category.assoc]
     apply hpre1)

set_option maxHeartbeats 1600000 in
/-- Auxiliary lemma for the `measured = true` branch of `idealSim_catchup`. -/
private theorem idealSim_catchup_meas {n m k ℓ t : ℕ} {D : QSys}
    (b : BufState n m k ℓ t) (hb : bufInv b) (hm : b.run.measured = true)
    (K_buf : RunState n m k ℓ t → (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ D))
    (K_id : (idealSys n m k ℓ t).S → (𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D))
    (hK : ∀ r, runInv r → b.startedA = r.aliceSent → b.startedB = r.sentB →
      let b' : BufState n m k ℓ t := ⟨r, b.startedA, b.startedB, false, false, false, false⟩
      K_buf r =
        if r.measured then
          (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
            K_id (mkIdealState b' r.x r.y)
        else
          (λ_ (Qubits n ⊗ Qubits n)).hom ≫
            measOrSample2 r.takenA r.takenB r.θ r.θ' (fun x y =>
              ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                K_id (mkIdealState b' x y))) :
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    let evalCatchup (st : (idealSys n m k ℓ t).S) : 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D :=
      (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
        ((post_secure.sim.catchup n m k ℓ t st.1).interp R st.2).eval
          (fun st' => ((λ_ (𝟙_ QSys)).inv ▷ (idealBase n m k ℓ t).Q) ≫
            (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
            K_id st')
    (bufCatchup n m k ℓ t b).eval K_buf =
      (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
        evalCatchup (mkIdealState b b.run.x b.run.y) := by
  intro R evalCatchup
  have hK_inv : ∀ r, runInv r → b.startedA = r.aliceSent → b.startedB = r.sentB → _ := hK
  rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
    stA, stB, nSA, nGA, nSB, nGB⟩
  dsimp only at hm; subst hm
  rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
  dsimp only [runInv] at hrun
  rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  have hpre : ∀ (st : (idealSys n m k ℓ t).S)
      (p₁ p₂ : 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q),
      p₁ ≫ K_id st = p₂ ≫ K_id st := fun st p₁ p₂ => by rw [idealQ_unique p₁ p₂]
  have hs : sentB = true := hmsS rfl
  subst hs
  dsimp only [bufCatchup]
  simp only [apply_ite RunState.measured, ite_self, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
  have hfin_step : ∀ (aS : Bool) (nGA' nGB' : Bool),
      (stA = aS) → (nGA' = true → aS = true) →
      runInv
        { x, θ, π, pa, au, θ', y, kIdeal,
          aliceSent := aS, sentB := true, takenA, takenB, passArmed, announced, measured := true,
          baDelivered, answered, abDelivered, judged, vbDelivered } →
      K_buf (bufFinish nGA' nGB'
        { x, θ, π, pa, au, θ', y, kIdeal,
          aliceSent := aS, sentB := true, takenA, takenB, passArmed, announced, measured := true,
          baDelivered, answered, abDelivered, judged, vbDelivered }) =
      (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
        evalCatchup (mkIdealState ⟨
          { x, θ, π, pa, au, θ', y, kIdeal,
            aliceSent, sentB := true, takenA, takenB, passArmed, announced, measured := true,
            baDelivered, answered, abDelivered, judged, vbDelivered },
          stA, stB, nSA, nGA', nSB, nGB'⟩ x y) := by
    intro aS nGA' nGB' hstA' hnGA' hrun'
    dsimp only [bufFinish]
    have haS : aS = (aliceSent || nSA) := hstA'.symm.trans hstA
    subst haS
    cases baDelivered
    · have han0 : answered = false := by cases answered; rfl; exact Bool.noConfusion (hanAB rfl).2
      have hab0 : abDelivered = false := by cases abDelivered; rfl; exact Bool.noConfusion (han0.symm.trans (habAn rfl))
      have hjd0 : judged = false := by cases judged; rfl; exact Bool.noConfusion (hab0.symm.trans (hjdMAb rfl).2)
      have hvb0 : vbDelivered = false := by cases vbDelivered; rfl; exact Bool.noConfusion (hjd0.symm.trans (hvbJ rfl))
      subst han0; subst hab0; subst hjd0; subst hvb0
      simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hK_inv _ hrun' hstA' hstB]
      simp only [↓reduceIte]
      cases aliceSent <;> cases nSA <;> try (simp at hstA; done)
      all_goals
        (dsimp only [evalCatchup, R]; dsimp_ideal;
         eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
           RunState.pass, RunState.finish, RunState.msg];
         simp only [← Category.assoc]; apply hpre)
    · cases answered
      · have hab0 : abDelivered = false := by cases abDelivered; rfl; cases habAn rfl
        have hjd0 : judged = false := by cases judged; rfl; exact Bool.noConfusion (hab0.symm.trans (hjdMAb rfl).2)
        have hvb0 : vbDelivered = false := by cases vbDelivered; rfl; exact Bool.noConfusion (hjd0.symm.trans (hvbJ rfl))
        subst hab0; subst hjd0; subst hvb0
        cases nGA'
        · simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hK_inv _ hrun' hstA' hstB]
          simp only [↓reduceIte]
          cases aliceSent <;> cases nSA <;> try (simp at hstA; done)
          all_goals
            (dsimp only [evalCatchup, R]; dsimp_ideal;
             eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
               RunState.pass, RunState.finish, RunState.msg];
             simp only [← Category.assoc]; apply hpre)
        · have haST : (aliceSent || nSA) = true := hnGA' rfl
          simp only [Bool.true_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hK_inv _ (by dsimp only [runInv] at hrun' ⊢; simp_all) hstA' hstB]
          simp only [↓reduceIte]
          cases aliceSent <;> cases nSA <;> try (simp at haST; done)
          all_goals
            (dsimp only [evalCatchup, R]; dsimp_ideal;
             eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
               RunState.pass, RunState.finish, RunState.msg];
             simp only [← Category.assoc]; apply hpre)
      · have haT : aliceSent = true := (hanAB rfl).1
        subst haT
        cases abDelivered
        · have hjd0 : judged = false := by cases judged; rfl; exact Bool.noConfusion (hjdMAb rfl).2
          have hvb0 : vbDelivered = false := by cases vbDelivered; rfl; exact Bool.noConfusion (hjd0.symm.trans (hvbJ rfl))
          subst hjd0; subst hvb0
          simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hK_inv _ hrun' hstA' hstB]
          simp only [↓reduceIte]
          dsimp only [evalCatchup, R]; dsimp_ideal
          eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
            RunState.pass, RunState.finish, RunState.msg]
          simp only [← Category.assoc]; apply hpre
        · cases judged <;> cases nGB'
          · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hK_inv _ hrun' hstA' hstB]
            simp only [↓reduceIte]
            dsimp only [evalCatchup, R]; dsimp_ideal
            eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
              RunState.pass, RunState.finish, RunState.msg]
            simp only [← Category.assoc]; apply hpre
          · simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.true_and, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte]
            rw [hK_inv _ (by dsimp only [runInv] at hrun' ⊢; simp_all) hstA' hstB]
            simp only [↓reduceIte]
            dsimp only [evalCatchup, R]; dsimp_ideal
            eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
              RunState.pass, RunState.finish, RunState.msg]
            simp only [← Category.assoc]; apply hpre
          · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hK_inv _ hrun' hstA' hstB]
            simp only [↓reduceIte]
            dsimp only [evalCatchup, R]; dsimp_ideal
            eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
              RunState.pass, RunState.finish, RunState.msg]
            simp only [← Category.assoc]; apply hpre
          · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hK_inv _ hrun' hstA' hstB]
            simp only [↓reduceIte]
            dsimp only [evalCatchup, R]; dsimp_ideal
            eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def,
              RunState.pass, RunState.finish, RunState.msg]
            simp only [← Category.assoc]; apply hpre
  cases hna : (nSA && !aliceSent)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hstA' : stA = aliceSent := by cases nSA <;> cases aliceSent <;> simp_all
    exact hfin_step aliceSent nGA nGB hstA' (fun h => hstA'.symm.trans (hnGA h))
      (by dsimp only [runInv]; simp_all)
  · simp only [↓reduceIte]
    have hstA' : stA = true := by cases nSA <;> cases aliceSent <;> simp_all
    exact hfin_step true nGA nGB hstA' (fun _ => rfl)
      (by dsimp only [runInv]; simp_all)

set_option maxHeartbeats 2400000 in
/-- Helper: evaluate `((post_secure.sim.catchup simS).whiskerL (𝟙_ QSys)).interp idealBaseR baseS`
when `b.run.measured = true`, or when `b.run.measured = false` and `b.newStartB = false`,
or when `b.run.measured = false` and `b.newStartB = true` (honest / adv / none).

We factor `catchup` ONCE here so all 10 `E` ports share it without duplicating `honest_mdi_bell_equiv`
or `prepAdvQ_measOrSample2`! -/
private theorem idealSim_catchup {n m k ℓ t : ℕ} {D : QSys}
    (b : BufState n m k ℓ t) (hb : bufInv b)
    (K_buf : RunState n m k ℓ t → (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ D))
    (K_id : (idealSys n m k ℓ t).S → (𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D))
    (hK : ∀ r, runInv r → b.startedA = r.aliceSent → b.startedB = r.sentB →
      let b' : BufState n m k ℓ t := ⟨r, b.startedA, b.startedB, false, false, false, false⟩
      K_buf r =
        if r.measured then
          (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
            K_id (mkIdealState b' r.x r.y)
        else
          (λ_ (Qubits n ⊗ Qubits n)).hom ≫
            measOrSample2 r.takenA r.takenB r.θ r.θ' (fun x y =>
              ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                K_id (mkIdealState b' x y))) :
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    let evalCatchup (st : (idealSys n m k ℓ t).S) : 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶ D :=
      (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
      ((post_secure.sim.catchup n m k ℓ t st.1).interp R st.2).eval
        (fun st' => ((λ_ (𝟙_ QSys)).inv ▷ (idealBase n m k ℓ t).Q) ≫
          (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
          K_id st')
    (bufCatchup n m k ℓ t b).eval K_buf =
      if b.run.measured then
        (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
          evalCatchup (mkIdealState b b.run.x b.run.y)
      else
        (λ_ (Qubits n ⊗ Qubits n)).hom ≫
          measOrSample2 b.run.takenA b.run.takenB b.run.θ b.run.θ' (fun x y =>
            ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
              evalCatchup (mkIdealState b x y)) := by
  intro R evalCatchup
  have hK_inv : ∀ r, runInv r → b.startedA = r.aliceSent → b.startedB = r.sentB → _ := hK
  rcases b with ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
    stA, stB, nSA, nGA, nSB, nGB⟩
  dsimp only [bufInv] at hb
  dsimp only at hb ⊢
  rcases hb with ⟨hrun, hstA, hstB, hnGA, hnGB⟩
  dsimp only [runInv] at hrun
  rcases hrun with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
  have hpre : ∀ (st : (idealSys n m k ℓ t).S)
      (p₁ p₂ : 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q),
      p₁ ≫ K_id st = p₂ ≫ K_id st := fun st p₁ p₂ => by rw [idealQ_unique p₁ p₂]
  have hpre1 : ∀ (st : (idealSys n m k ℓ t).S)
      (p₁ p₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q),
      p₁ ≫ K_id st = p₂ ≫ K_id st := fun st p₁ p₂ => by rw [idealQ_unique p₁ p₂]
  cases measured
  · -- `measured = false`
    have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
    subst hba0
    have han0 : answered = false := by cases answered; rfl; exact Bool.noConfusion (hbaM (hanAB rfl).2)
    subst han0
    have hab0 : abDelivered = false := by cases abDelivered; rfl; cases habAn rfl
    subst hab0
    have hjd0 : judged = false := by cases judged; rfl; exact Bool.noConfusion (hjdMAb rfl).1
    subst hjd0
    have hvb0 : vbDelivered = false := by cases vbDelivered; rfl; cases hvbJ rfl
    subst hvb0
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases nSB
    · -- `nSB = false`: no measurement in catchup
      dsimp only [bufCatchup, bufFinish]
      simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
      cases aliceSent <;> cases nSA <;>
        (simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
           Bool.false_and, Bool.false_eq_true, ↓reduceIte];
         rw [hK_inv _ (by dsimp only [runInv]; simp_all) (by simp_all) (by simp_all)];
         simp only [Bool.false_eq_true, ↓reduceIte];
         refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_);
         dsimp only [evalCatchup, R]; dsimp_ideal;
         eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_A_Prepare.eq_def];
         simp only [← Category.assoc]; apply hpre1)
    · -- `nSB = true`: measurement happens in catchup!
      dsimp only [bufCatchup, bufFinish]
      simp only [apply_ite RunState.measured, apply_ite RunState.announced,
        apply_ite RunState.passArmed, apply_ite RunState.sentB,
        apply_ite RunState.takenB, apply_ite RunState.takenA, apply_ite RunState.θ,
        apply_ite RunState.θ', ite_self, Bool.true_and, Bool.not_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
      · -- Honest Bell-measurement branch!
        have hpT : passArmed = true := by cases passArmed; simp at hHon; rfl
        have haT : aliceSent = true := hpA hpT
        have hannN : announced = none := by cases announced; rfl; simp at hHon
        have htAF : takenA = false := by
          have h1 := hpAt hpT (by simp [hannN]); cases takenA; rfl; cases h1
        have htBF : takenB = false := by
          cases sentB
          · cases takenB; rfl; cases htB rfl
          · cases takenB; rfl; simp at hHon
        subst hpT; subst haT; subst hannN; subst htAF; subst htBF
        conv_lhs =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and, Option.isNone_none,
            Bool.not_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure]
        let mkHon (ba : Bits n × Bits n) (x' y' : Bits n) : RunState n m k ℓ t :=
          { x := x', θ, π, pa, au, θ', y := y', kIdeal,
            aliceSent := true, sentB := true, takenA := true, takenB := true, passArmed := true,
            announced := some ba, measured := true, baDelivered := false, answered := false,
            abDelivered := false, judged := false, vbDelivered := false }
        have hK_hon : ∀ ba x' y',
            K_buf (mkHon ba x' y') =
            (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
              K_id (mkIdealState ⟨mkHon ba x' y', stA, stB, false, false, false, false⟩ x' y') := fun ba x' y' => by
          rw [hK_inv _ (by dsimp only [mkHon, runInv]; simp) (by simp_all [mkHon]) (by simp_all [mkHon])]
          simp only [mkHon, ↓reduceIte]
        simp only [show ∀ ba x' y',
            { x := x', θ, π, pa, au, θ', y := y', kIdeal,
              aliceSent := true, sentB := true, takenA := true, takenB := true, passArmed := true,
              announced := some ba, measured := true, baDelivered := false, answered := false,
              abDelivered := false, judged := false, vbDelivered := false } = mkHon ba x' y' from
          fun _ _ _ => rfl, hK_hon]
        -- LHS reduces via `eprN_meas_select` / `honest_mdi_bell_equiv`
        have hlhs : ∀ ba,
            prepHonestQ n ≫ AC.Register.case (eprMeasAQ θ) (fun x' =>
              AC.Register.case (eprMeasBQ θ') (fun y' =>
                eprResetQ n ≫ (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
                  K_id (mkIdealState ⟨mkHon ba x' y', stA, stB, false, false, false, false⟩ x' y'))) =
            (λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) ≫
              eprN n ≫
                AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
                  ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
                  (fun x' => (λ_ (Qubits n)).hom ≫
                    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                      (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                      (fun y' => (λ_ (𝟙_ QSys)).hom ≫
                        ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                        K_id (mkIdealState ⟨mkHon ba x' y', stA, stB, false, false, false, false⟩ x' y'))) := fun ba => by
          rw [show prepHonestQ n =
              (λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) ≫
                eprN n ≫ (λ_ (Qubits n ⊗ Qubits n)).inv from by
            unfold prepHonestQ; qroute]
          rw [Category.assoc, Category.assoc, Category.assoc]
          congr 1; congr 1; congr 1
          rw [AC.Register.comp_case]
          refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (Qubits n)) ?_ ?_
          · unfold eprMeasAQ; monoidal
          · intro x'
            simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
              Category.id_comp, AC.Register.comp_case]
            refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
            · unfold eprMeasBQ; monoidal
            · intro y'
              simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
                Category.id_comp, ← Category.assoc]
              congr 1; unfold eprResetQ; qroute
        refine (congrArg (ACLang.sample (C := QSys) (Bits n × Bits n)) (funext hlhs)).trans ?_
        -- RHS: evaluate `catchup` on `idealSys` (with `sentB = false` or `sentB = true`)
        let rPre : RunState n m k ℓ t :=
          { x, θ, π, pa, au, θ', y, kIdeal,
            aliceSent := true, sentB, takenA := false, takenB := false, passArmed := true,
            announced := none, measured := false, baDelivered := false, answered := false,
            abDelivered := false, judged := false, vbDelivered := false }
        have hrhs : ∀ x₀ y₀,
            ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
              evalCatchup (mkIdealState ⟨rPre, stA, stB, nSA, nGA, true, nGB⟩ x₀ y₀) =
            ((λ_ (𝟙_ QSys)).inv ≫ (prepBB84 x₀ θ ⊗ₘ prepBB84 y₀ θ')) ≫
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                (fun ba => (λ_ (𝟙_ QSys)).hom ≫
                  ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                  K_id (mkIdealState ⟨mkHon ba x₀ (mdiFlip y₀ θ' ba.1 ba.2),
                    stA, stB, false, false, false, false⟩ x₀ (mdiFlip y₀ θ' ba.1 ba.2))) := fun x₀ y₀ => by
          cases sentB
          · dsimp only [evalCatchup, R, rPre, mkHon]; dsimp_ideal
            eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_B_Prepare.eq_def,
              mdiFlip_mdiFlip]
            simp only [← Category.assoc, AC.Register.comp_case]
            symm
            refine case_eq_of_factor (p := IsUnitObj.iso.inv) (q := (λ_ (𝟙_ QSys)).inv) ?_ ?_
            · dsimp only [idealUnit, IsUnitObj.iso, Iso.trans_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv]
              qroute
            · intro ba
              simp only [← Category.assoc]
              exact congrArg (· ≫ K_id _) (idealQ_unique _ _)
          · dsimp only [evalCatchup, R, rPre, mkHon]; dsimp_ideal
            eval_ideal [mkIdealState, post_secure.sim.catchup.eq_def, MDI_MEAS.handle_B_Poll.eq_def,
              mdiFlip_mdiFlip]
            simp only [← Category.assoc, AC.Register.comp_case]
            symm
            refine case_eq_of_factor (p := IsUnitObj.iso.inv) (q := (λ_ (𝟙_ QSys)).inv) ?_ ?_
            · dsimp only [idealUnit, IsUnitObj.iso, Iso.trans_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv]
              qroute
            · intro ba
              simp only [← Category.assoc]
              exact congrArg (· ≫ K_id _) (idealQ_unique _ _)
        simp_rw [show ∀ x₀ y₀,
            mkIdealState ⟨
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent := true, sentB, takenA := false, takenB := false, passArmed := true,
                announced := none, measured := false, baDelivered := false, answered := false,
                abDelivered := false, judged := false, vbDelivered := false },
              stA, stB, nSA, nGA, true, nGB⟩ x₀ y₀ =
            mkIdealState ⟨rPre, stA, stB, nSA, nGA, true, nGB⟩ x₀ y₀ from fun _ _ => rfl, hrhs]
        let kOut : Bits n → Bits n → Bits n × Bits n → (𝟙_ QSys ⟶ D) := fun x' y' ba =>
          ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
          K_id (mkIdealState ⟨mkHon ba x' y', stA, stB, false, false, false, false⟩ x' y')
        have hbell := honest_mdi_bell_equiv θ θ' kOut
        have hdisc : (λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) =
            (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
              (λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) :=
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        try simp only [measOrSample2, measOrSample1, Bool.false_eq_true, ↓reduceIte]
        rw [← comp_sample_hom, ← comp_sample_hom, ← Category.assoc ((λ_ _).hom), hdisc]
        simp only [Category.assoc]
        conv_rhs => rw [← comp_sample_hom (f := AC.Affine.discard (Qubits n))]
        exact congrArg _ (congrArg _ (congrArg _ (congrArg _ hbell)))
      · -- Adversarial or not-yet-announced branch
        simp only [hHon, Bool.false_eq_true, ↓reduceIte]
        cases announced with
        | none =>
          have hHonF : (passArmed && Option.isNone (none : Option (Bits n × Bits n)) && (!sentB || !takenB)) = false :=
            Bool.eq_false_iff.mpr hHon
          have hrun_sb : ∀ aS : Bool, (aliceSent = true → aS = true) →
              runInv
                { x, θ, π, pa, au, θ', y, kIdeal,
                  aliceSent := aS, sentB := true, takenA, takenB, passArmed,
                  announced := none, measured := false, baDelivered := false, answered := false,
                  abDelivered := false, judged := false, vbDelivered := false } := fun aS haS =>
            ⟨fun h => haS (htA h), fun _ => rfl, fun h => haS (hpA h),
              fun h _ => hpAt h rfl, (fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), (fun h => by cases h),
              (fun _ h => by cases h), (fun h => by cases h)⟩
          have hstA' : stA = (if nSA && !aliceSent then true else aliceSent) := by
            rw [hstA]; cases aliceSent <;> cases nSA <;> rfl
          have hstB' : stB = true := by rw [hstB]; simp
          have hrun' : runInv
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent := if nSA && !aliceSent then true else aliceSent,
                sentB := true, takenA, takenB, passArmed,
                announced := none, measured := false, baDelivered := false, answered := false,
                abDelivered := false, judged := false, vbDelivered := false } :=
            hrun_sb _ (by cases aliceSent <;> cases nSA <;> decide)
          cases hna : (nSA && !aliceSent)
          · simp only [hna, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure] at hstA' hrun' ⊢
            rw [hK_inv _ hrun' hstA' hstB']
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
            have hnone := idealSim_catchup_none x θ π pa au θ' y kIdeal aliceSent sentB takenA takenB passArmed
              stA stB nSA nGA nGB K_id hHonF x₀ y₀
            simp only [hna, Bool.false_eq_true, ↓reduceIte] at hnone
            exact hnone
          · simp only [hna, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure] at hstA' hrun' ⊢
            rw [hK_inv _ hrun' hstA' hstB']
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
            have hnone := idealSim_catchup_none x θ π pa au θ' y kIdeal aliceSent sentB takenA takenB passArmed
              stA stB nSA nGA nGB K_id hHonF x₀ y₀
            simp only [hna, ↓reduceIte] at hnone
            exact hnone
        | some ba =>
          rcases ba with ⟨b0, a0⟩
          have hpF : passArmed = false := by
            cases passArmed; rfl
            exfalso; exact Bool.noConfusion (hpAm rfl (by simp))
          subst hpF
          let mkAdv (x' y' : Bits n) : RunState n m k ℓ t :=
            { x := x', θ, π, pa, au, θ', y := y', kIdeal,
              aliceSent := if nSA && !aliceSent then true else aliceSent,
              sentB := true, takenA, takenB, passArmed := false,
              announced := some (b0, a0), measured := true,
              baDelivered := false, answered := false, abDelivered := false,
              judged := false, vbDelivered := false }
          have hK_adv : ∀ x' y',
              K_buf (mkAdv x' y') =
              (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
                K_id (mkIdealState ⟨mkAdv x' y', stA, stB, false, false, false, false⟩ x' y') := fun x' y' => by
            rw [hK_inv _ (by dsimp only [mkAdv, runInv]; cases aliceSent <;> cases nSA <;> simp_all)
              (by dsimp only [mkAdv]; cases aliceSent <;> cases nSA <;> simp_all) (by simp_all [mkAdv])]
            simp only [mkAdv, ↓reduceIte]
          have hreset : ∀ x' y',
              eprResetQ n ≫
                (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
                K_id (mkIdealState ⟨mkAdv x' y', stA, stB, false, false, false, false⟩ x' y') =
              (λ_ (𝟙_ QSys)).hom ≫
                ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                K_id (mkIdealState ⟨mkAdv x' y', stA, stB, false, false, false, false⟩ x' y') := fun x' y' => by
            simp only [← Category.assoc]; congr 1; unfold eprResetQ; qroute
          have hcase : ∀ (k : Bits n → (𝟙_ QSys ⊗ 𝟙_ QSys ⟶ D)),
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys) (eprMeasBQ θ') k =
              (λ_ (Qubits n)).hom ≫
                AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys) ((λ_ (Qubits n)).inv ≫ eprMeasBQ θ') k :=
            fun k => by rw [AC.Register.comp_case, Iso.hom_inv_id_assoc]
          cases hna : (nSA && !aliceSent) <;>
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and,
              HProg.eval_map, HProg.eval_meas, HProg.eval_pure]
            simp only [mkAdv, hna, Bool.false_eq_true, ↓reduceIte] at hK_adv hreset
            simp_rw [hK_adv, hreset, hcase]
            rw [prepAdvQ_measOrSample2 takenA takenB θ θ' b0 a0 _]
            refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
            have hadv := idealSim_catchup_adv x θ π pa au θ' y kIdeal b0 a0 aliceSent sentB takenA takenB
              stA stB nSA nGA nGB K_id x₀ y₀
            simp only [hna, Bool.false_eq_true, ↓reduceIte] at hadv
            exact hadv
  · -- `measured = true`
    simp only [↓reduceIte]
    exact idealSim_catchup_meas ⟨⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB,
        passArmed, announced, true, baDelivered, answered, abDelivered, judged, vbDelivered⟩,
      stA, stB, nSA, nGA, nSB, nGB⟩
      ⟨⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩,
        hstA, hstB, hnGA, hnGB⟩ rfl K_buf K_id hK_inv

private theorem hprog_interp_bind {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    {A B C : QSys} {α β : Type}
    (p : HProg I A B α) (k : α → HProg I B C β) (s : R.S) :
    (p.bind k).interp R s = (p.interp R s).bind (fun r => (k r.1).interp R r.2) := by
  induction p generalizing s with
  | pure a => rfl
  | map f p ih => simp only [HProg.bind, HProg.interp, ih]
  | draw T _ _ _ f ih => simp only [HProg.bind, HProg.interp, ih]
  | meas T _ m f ih => simp only [HProg.bind, HProg.interp, ih]
  | ask j q f g ih =>
    simp only [HProg.bind, HProg.interp]
    rw [HProg.bind_assoc]
    congr 1; congr 1; funext a
    simp only [HProg.bind, ih a.1 k a.2]

/-- Helper to factor `idealSys.stepM (.inr e)` into `catchup` followed by the `e`-body. -/
private theorem besideR_map_bind_catchup {n m k ℓ t : ℕ}
    {A : Type} [CanHold QSys A] {qOut : Option QSys}
    (body : post_secure.sim.State n m k ℓ t →
      HProg ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t)))
        (post_secure.sim.hsys n m k ℓ t).Q
        (qObj qOut ⊗ (post_secure.sim.hsys n m k ℓ t).Q)
        (A × post_secure.sim.State n m k ℓ t))
    (st : (idealSys n m k ℓ t).S) :
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    ((HProg.map (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv
      (((HProg.map (λ_ (𝟙_ QSys)).hom ((post_secure.sim.catchup n m k ℓ t st.1).bind body)).interp R st.2).bind
        fun r => HProg.map (α_ (qObj qOut) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom
          (HProg.pure (r.1.1, (r.1.2, r.2))))).eval
        (fun r => writeQ (C := QSys) r.1 qOut ⊗ₘ writeP (C := QSys) r.2 (idealSys n m k ℓ t).Q)) =
    (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
      ((post_secure.sim.catchup n m k ℓ t st.1).interp R st.2).eval
        (fun st' => ((λ_ (𝟙_ QSys)).inv ▷ (idealBase n m k ℓ t).Q) ≫
          (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
          ((α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
            ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
            ((body st'.1).interp R st'.2).eval
              (fun r => (α_ (qObj qOut) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
                (writeQ (C := QSys) r.1.1 qOut ⊗ₘ writeP (C := QSys) (r.1.2, r.2) (idealSys n m k ℓ t).Q)))) := by
  dsimp only [HProg.interp]
  rw [hprog_interp_bind, HProg.eval_map, HProg.eval_bind, HProg.eval_map, HProg.eval_bind]
  simp only [HProg.eval_map, HProg.eval_pure, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]

/-- Polymorphic factoring of `writeQ q none ⊗ₘ (f₁ ≫ f₂ ≫ writeP s Q₃)` avoiding unfolding `Q₃`. -/
private theorem tensor_writeQ_meas_factor {T : Type} [CanHold QSys T] (q : T)
    {Q₁ Q₂ Q₃ : QSys} (f₁ : Q₁ ⟶ Q₂) (f₂ : Q₂ ⟶ Q₃) {S : Type} [CanHold QSys S] (s : S) :
    (writeQ (C := QSys) q none ⊗ₘ (f₁ ≫ f₂ ≫ writeP (C := QSys) s Q₃)) =
    (𝟙 (𝟙_ QSys) ⊗ₘ (f₁ ≫ f₂)) ≫ (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) s Q₃) := by
  rw [← Category.assoc f₁ f₂, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

private theorem tensor_prep_ideal {A B Q₁ Q₂ : QSys} (p : A ⟶ B) (u : Q₁ ⟶ Q₂) :
    (𝟙 A ⊗ₘ u) ≫ (p ▷ Q₂) = (p ⊗ₘ u) := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

private theorem tensor_writeQ_prep_right {n : ℕ} {Q₁ Q₂ : QSys} {T S : Type} [CanHold QSys T] [CanHold QSys S]
    (p : 𝟙_ QSys ⟶ Qubits n) (u : Q₁ ⟶ Q₂) (t : T) (s : S) :
    (p ⊗ₘ (u ≫ writeP (C := QSys) s Q₂)) ≫ (writeQ (C := QSys) t (some (Qubits n)) ▷ (AC.reg QSys S ⊗ Q₂)) =
    (p ⊗ₘ u) ≫ (writeQ (C := QSys) t (some (Qubits n)) ⊗ₘ writeP (C := QSys) s Q₂) := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

private theorem ideal_vac_writeQ_right {n : ℕ} {Q : QSys} {T S : Type} [CanHold QSys T] [CanHold QSys S]
    (u : 𝟙_ QSys ⟶ Q) (v : 𝟙_ QSys ⟶ Qubits n) (t : T) (s : S) :
    u ≫ writeP (C := QSys) s Q ≫ (λ_ (AC.reg QSys S ⊗ Q)).inv ≫
      (v ▷ (AC.reg QSys S ⊗ Q)) ≫ (writeQ (C := QSys) t (some (Qubits n)) ▷ (AC.reg QSys S ⊗ Q)) =
    (λ_ (𝟙_ QSys)).inv ≫ (v ⊗ₘ u) ≫ (writeQ (C := QSys) t (some (Qubits n)) ⊗ₘ writeP (C := QSys) s Q) := by
  rw [← Category.assoc u (writeP (C := QSys) s Q),
    leftUnitor_inv_naturality_assoc, ← MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_comp_tensorHom]

private theorem tensor_vac_ideal {n : ℕ} {Q₁ Q₂ Q₃ : QSys} {T S : Type} [CanHold QSys T] [CanHold QSys S]
    (v : 𝟙_ QSys ⟶ Qubits n) (f₁ : Q₁ ⟶ Q₂) (f₂ : Q₂ ⟶ Q₃) (t : T) (s : S) :
    ((𝟙 (𝟙_ QSys) ⊗ₘ (f₁ ≫ f₂)) ≫ (v ▷ Q₃)) ≫ (writeQ (C := QSys) t (some (Qubits n)) ⊗ₘ writeP (C := QSys) s Q₃) =
    (v ▷ Q₁) ≫ (writeQ (C := QSys) t (some (Qubits n)) ⊗ₘ (f₁ ≫ f₂ ≫ writeP (C := QSys) s Q₃)) := by
  rw [← Category.assoc f₁ f₂, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    MonoidalCategory.tensorHom_comp_tensorHom,
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- Factor any `idealSys.stepM (.inr e)` (with `qIn = none`) into `catchup` followed by `body`. -/
private theorem besideR_step_catchup {n m k ℓ t : ℕ}
    {A : Type} [CanHold QSys A] {qOut : Option QSys}
    {lhs : (idealSys n m k ℓ t).S →
      (𝟙_ QSys ⊗ (idealSys n m k ℓ t).Q ⟶
        packQ (C := QSys) A qOut ⊗ AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q)}
    (body : post_secure.sim.State n m k ℓ t →
      HProg ((KeyE ℓ).sum ((SimHAssumpQ n m k ℓ t).sum (EPost n m k ℓ t)))
        (post_secure.sim.hsys n m k ℓ t).Q
        (qObj qOut ⊗ (post_secure.sim.hsys n m k ℓ t).Q)
        (A × post_secure.sim.State n m k ℓ t))
    (hlhs : ∀ st : (idealSys n m k ℓ t).S,
      let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      lhs st =
      ((HProg.map (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv
        (((HProg.map (λ_ (𝟙_ QSys)).hom ((post_secure.sim.catchup n m k ℓ t st.1).bind body)).interp R st.2).bind
          fun r => HProg.map (α_ (qObj qOut) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom
            (HProg.pure (r.1.1, (r.1.2, r.2))))).eval
          (fun r => writeQ (C := QSys) r.1 qOut ⊗ₘ writeP (C := QSys) r.2 (idealSys n m k ℓ t).Q)))
    (st : (idealSys n m k ℓ t).S) :
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    lhs st =
    (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
      ((post_secure.sim.catchup n m k ℓ t st.1).interp R st.2).eval
        (fun st' => ((λ_ (𝟙_ QSys)).inv ▷ (idealBase n m k ℓ t).Q) ≫
          (α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
          ((α_ (𝟙_ QSys) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).inv ≫
            ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) ≫
            ((body st'.1).interp R st'.2).eval
              (fun r => (α_ (qObj qOut) (post_secure.sim.hsys n m k ℓ t).Q (idealBase n m k ℓ t).Q).hom ≫
                (writeQ (C := QSys) r.1.1 qOut ⊗ₘ writeP (C := QSys) (r.1.2, r.2) (idealSys n m k ℓ t).Q)))) :=
  (hlhs st).trans (besideR_map_bind_catchup body st)

set_option maxHeartbeats 3200000 in
/-- Step simulation for `MDI_MEAS.E` ports (`TakeA`, `TakeB`, `Announce`, `Pass`). -/
private theorem idealSim_port_EM (n m k ℓ t : ℕ)
    (em : (MDI_MEAS.E n).Port) (q : (PostI n m k ℓ t).Q (.inr (.inl em)))
    (b : BufState n m k ℓ t) (hb : bufInv b) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl em))
    letI := (PostI n m k ℓ t).canA (.inr (.inl em))
    ((MDIRunIdealBuf n m k ℓ t).handle (.inr (.inl em)) q b).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inr (.inl em))) ⊗ₘ
        mapBufToIdeal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inr (.inl em))) ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫
      (idealSys n m k ℓ t).stepM (.inr (.inl em)) := by
  let _ := (PostI n m k ℓ t).canQ (.inr (.inl em))
  let _ := (PostI n m k ℓ t).canA (.inr (.inl em))
  have hwrap : ∀ {D : QSys}
      (step : packQ (C := QSys) ((PostI n m k ℓ t).Q (.inr (.inl em))) none ⊗
        AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q ⟶ D),
      (writeQ (C := QSys) q none ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫ step =
        if b.run.measured then
          (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
            ((writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b b.run.x b.run.y) (idealSys n m k ℓ t).Q) ≫ step)
        else
          (λ_ (Qubits n ⊗ Qubits n)).hom ≫
            measOrSample2 b.run.takenA b.run.takenB b.run.θ b.run.θ' (fun x y =>
              ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                ((writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b x y) (idealSys n m k ℓ t).Q) ≫ step)) := by
    intro D step
    cases hm : b.run.measured
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mapBufToIdeal_rhs_unmeas _ _ hm]
    · simp only [↓reduceIte]
      rw [mapBufToIdeal_rhs_meas _ _ hm]
      exact congrArg (· ≫ (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b b.run.x b.run.y) (idealSys n m k ℓ t).Q) ≫ step)
        (idealQ_unique _ _)
  cases em
  · -- `TakeA`
    cases q
    rw [hwrap]
    simp_rw [besideR_step_catchup (A := Bool) (qOut := some (Qubits n)) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inl .TakeA))) _ (fun ⟨s1, s2⟩ => by
      have h0 := (idealSys n m k ℓ t).step_written (.inr (.inl .TakeA)) () ⟨s1, s2⟩
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
      cases s1; rw [post_secure.sim.handle__part_mm_E_TakeA.eq_def] at h0; exact h0)]
    dsimp only [MDIRunIdealBuf, bufHandle]
    simp only [HProg.eval_bind, HProg.eval_pure]
    refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
    rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
      announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
    dsimp only [runInv] at hr
    rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
    cases measured
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [runBothHandle]
      by_cases hT : aliceSent && !takenA && !passArmed && announced.isNone
      · have haT : aliceSent = true := by cases aliceSent <;> simp_all
        have htF : takenA = false := by cases takenA <;> simp_all
        have hpF : passArmed = false := by cases passArmed <;> simp_all
        have hann : announced = none := by cases announced <;> simp_all
        subst haT; subst htF; subst hpF; subst hann
        simp only [Bool.not_false, Bool.and_true, Option.isNone_none, ↓reduceIte,
          HProg.eval_map, HProg.eval_pure, mapBufToIdeal, Bool.false_eq_true]
        let kT : Bits n → Bits n →
            (𝟙_ QSys ⟶ AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q) :=
          fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys)
            (mkIdealState ⟨
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent := true, sentB, takenA := true, takenB, passArmed := false,
                announced := none, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered },
              b.startedA, b.startedB, false, false, false, false⟩ x₀ y₀) (idealSys n m k ℓ t).Q
        have htk := takeAQ_measOrSample2 (n := n) takenB θ θ' kT
        have hwrap' : takeAQ n ≫ (writeQ (C := QSys) true (some (Qubits n)) ⊗ₘ measOrSample2 true takenB θ θ' kT) =
            (takeAQ n ≫ (Qubits n ◁ measOrSample2 true takenB θ θ' kT)) ≫
              (writeQ (C := QSys) true (some (Qubits n)) ▷ _) := by
          rw [Category.assoc, MonoidalCategory.tensorHom_def']
        rw [hwrap', htk, Category.assoc, ← measOrSample2_comp]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal
        eval_ideal [mkIdealState, MDI_MEAS.handle_E_TakeA.eq_def, kT]
        simp only [← Category.assoc]
        trans ((λ_ (𝟙_ QSys)).inv ≫ (prepBB84 x₀ θ ⊗ₘ idealUnit n m k ℓ t) ≫
          (writeQ (C := QSys) true (some (Qubits n)) ⊗ₘ writeP (C := QSys)
            (mkIdealState ⟨
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent := true, sentB, takenA := true, takenB, passArmed := false,
                announced := none, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered },
              b.startedA, b.startedB, false, false, false, false⟩ x₀ y₀) (idealSys n m k ℓ t).Q))
        · rw [Category.assoc, tensor_writeQ_prep_right]; rfl
        · simp only [← Category.assoc]
          refine congrArg (· ≫ _) ?_
          dsimp only [idealUnit]; qroute
      · simp only [hT, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure,
          mapBufToIdeal, takeNothingQ]
        let kN (x₀ y₀ : Bits n) : (idealSys n m k ℓ t).S :=
          mkIdealState ⟨
            { x, θ, π, pa, au, θ', y, kIdeal,
              aliceSent, sentB, takenA, takenB, passArmed,
              announced, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered },
            b.startedA, b.startedB, false, false, false, false⟩ x₀ y₀
        have hlhs : (vacuum n ▷ (Qubits n ⊗ Qubits n)) ≫
            (writeQ (C := QSys) false (some (Qubits n)) ⊗ₘ measOrSample2 takenA takenB θ θ'
              (fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q)) =
            (λ_ (Qubits n ⊗ Qubits n)).hom ≫ measOrSample2 takenA takenB θ θ' (fun x₀ y₀ =>
              (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ idealUnit n m k ℓ t) ≫
                (writeQ (C := QSys) false (some (Qubits n)) ⊗ₘ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q)) := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← MonoidalCategory.whisker_exchange]
          have h1 : (𝟙_ QSys ◁ measOrSample2 takenA takenB θ θ'
              (fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q)) =
              (λ_ (Qubits n ⊗ Qubits n)).hom ≫ measOrSample2 takenA takenB θ θ'
                (fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q) ≫
                (λ_ _).inv := by
            rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
          rw [Category.assoc, h1, Category.assoc, Category.assoc, ← measOrSample2_comp]
          refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
          simp only [Category.assoc]
          exact ideal_vac_writeQ_right (idealUnit n m k ℓ t) (vacuum n) false (kN x₀ y₀)
        rw [hlhs]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp only [kN]
        cases aliceSent <;> cases takenA <;> cases passArmed <;> cases announced <;>
          (try (exfalso; simp at hT; done)) <;>
          (dsimp_ideal;
           eval_ideal [mkIdealState, MDI_MEAS.handle_E_TakeA.eq_def];
           simp only [← Category.assoc];
           refine congrArg (· ≫ _) ?_;
           dsimp only [idealUnit]; qroute)
    · -- `measured = true` on `TakeA`: `announced.isSome = true`, so `takeNothingQ`!
      have hann : announced.isSome = true := hmsA rfl
      cases announced
      · cases hann
      · simp only [↓reduceIte, runBothHandle, Option.isNone_some, Bool.and_false,
          Bool.false_eq_true, HProg.eval_map, HProg.eval_pure, mapBufToIdeal, takeNothingQ]
        dsimp_ideal
        eval_ideal [mkIdealState, MDI_MEAS.handle_E_TakeA.eq_def]
        rw [← tensor_vac_ideal (vacuum n) (AC.Affine.discard (Qubits n ⊗ Qubits n)) (idealUnit n m k ℓ t) false _]
        simp only [← Category.assoc]
        refine congrArg (· ≫ _) ?_
        dsimp only [idealUnit]; qroute
  · -- `TakeB`
    cases q
    rw [hwrap]
    simp_rw [besideR_step_catchup (A := Bool) (qOut := some (Qubits n)) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inl .TakeB))) _ (fun ⟨s1, s2⟩ => by
      have h0 := (idealSys n m k ℓ t).step_written (.inr (.inl .TakeB)) () ⟨s1, s2⟩
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
      cases s1; rw [post_secure.sim.handle__part_mm_E_TakeB.eq_def] at h0; exact h0)]
    dsimp only [MDIRunIdealBuf, bufHandle]
    simp only [HProg.eval_bind, HProg.eval_pure]
    refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
    rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
      announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
    dsimp only [runInv] at hr
    rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
    cases measured
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [runBothHandle]
      by_cases hT : sentB && !takenB && announced.isNone
      · have hsT : sentB = true := by cases sentB <;> simp_all
        have htF : takenB = false := by cases takenB <;> simp_all
        have hann : announced = none := by cases announced <;> simp_all
        subst hsT; subst htF; subst hann
        simp only [Bool.not_false, Bool.and_true, Option.isNone_none, ↓reduceIte,
          HProg.eval_map, HProg.eval_pure, mapBufToIdeal, Bool.false_eq_true]
        let kT : Bits n → Bits n →
            (𝟙_ QSys ⟶ AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q) :=
          fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys)
            (mkIdealState ⟨
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent, sentB := true, takenA, takenB := true, passArmed,
                announced := none, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered },
              b.startedA, b.startedB, false, false, false, false⟩ x₀ y₀) (idealSys n m k ℓ t).Q
        have htk := takeBQ_measOrSample2 (n := n) takenA θ θ' kT
        have hwrap' : takeBQ n ≫ (writeQ (C := QSys) true (some (Qubits n)) ⊗ₘ measOrSample2 takenA true θ θ' kT) =
            (takeBQ n ≫ (Qubits n ◁ measOrSample2 takenA true θ θ' kT)) ≫
              (writeQ (C := QSys) true (some (Qubits n)) ▷ _) := by
          rw [Category.assoc, MonoidalCategory.tensorHom_def']
        rw [hwrap', htk, Category.assoc, ← measOrSample2_comp]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal
        eval_ideal [mkIdealState, MDI_MEAS.handle_E_TakeB.eq_def, kT]
        simp only [← Category.assoc]
        trans ((λ_ (𝟙_ QSys)).inv ≫ (prepBB84 y₀ θ' ⊗ₘ idealUnit n m k ℓ t) ≫
          (writeQ (C := QSys) true (some (Qubits n)) ⊗ₘ writeP (C := QSys)
            (mkIdealState ⟨
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent, sentB := true, takenA, takenB := true, passArmed,
                announced := none, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered },
              b.startedA, b.startedB, false, false, false, false⟩ x₀ y₀) (idealSys n m k ℓ t).Q))
        · rw [Category.assoc, tensor_writeQ_prep_right]; rfl
        · simp only [← Category.assoc]
          refine congrArg (· ≫ _) ?_
          dsimp only [idealUnit]; qroute
      · simp only [hT, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure,
          mapBufToIdeal, takeNothingQ]
        let kN (x₀ y₀ : Bits n) : (idealSys n m k ℓ t).S :=
          mkIdealState ⟨
            { x, θ, π, pa, au, θ', y, kIdeal,
              aliceSent, sentB, takenA, takenB, passArmed,
              announced, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered },
            b.startedA, b.startedB, false, false, false, false⟩ x₀ y₀
        have hlhs : (vacuum n ▷ (Qubits n ⊗ Qubits n)) ≫
            (writeQ (C := QSys) false (some (Qubits n)) ⊗ₘ measOrSample2 takenA takenB θ θ'
              (fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q)) =
            (λ_ (Qubits n ⊗ Qubits n)).hom ≫ measOrSample2 takenA takenB θ θ' (fun x₀ y₀ =>
              (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ idealUnit n m k ℓ t) ≫
                (writeQ (C := QSys) false (some (Qubits n)) ⊗ₘ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q)) := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← MonoidalCategory.whisker_exchange]
          have h1 : (𝟙_ QSys ◁ measOrSample2 takenA takenB θ θ'
              (fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q)) =
              (λ_ (Qubits n ⊗ Qubits n)).hom ≫ measOrSample2 takenA takenB θ θ'
                (fun x₀ y₀ => idealUnit n m k ℓ t ≫ writeP (C := QSys) (kN x₀ y₀) (idealSys n m k ℓ t).Q) ≫
                (λ_ _).inv := by
            rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
          rw [Category.assoc, h1, Category.assoc, Category.assoc, ← measOrSample2_comp]
          refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
          simp only [Category.assoc]
          exact ideal_vac_writeQ_right (idealUnit n m k ℓ t) (vacuum n) false (kN x₀ y₀)
        rw [hlhs]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp only [kN]
        cases sentB <;> cases takenB <;> cases announced <;>
          (try (exfalso; simp at hT; done)) <;>
          (dsimp_ideal;
           eval_ideal [mkIdealState, MDI_MEAS.handle_E_TakeB.eq_def];
           simp only [← Category.assoc];
           refine congrArg (· ≫ _) ?_;
           dsimp only [idealUnit]; qroute)
    · have hann : announced.isSome = true := hmsA rfl
      cases announced
      · cases hann
      · simp only [↓reduceIte, runBothHandle, Option.isNone_some, Bool.and_false,
          Bool.false_eq_true, HProg.eval_map, HProg.eval_pure, mapBufToIdeal, takeNothingQ]
        dsimp_ideal
        eval_ideal [mkIdealState, MDI_MEAS.handle_E_TakeB.eq_def]
        rw [← tensor_vac_ideal (vacuum n) (AC.Affine.discard (Qubits n ⊗ Qubits n)) (idealUnit n m k ℓ t) false _]
        simp only [← Category.assoc]
        refine congrArg (· ≫ _) ?_
        dsimp only [idealUnit]; qroute
  · -- `Announce`
    rw [hwrap]
    simp_rw [besideR_step_catchup (A := Unit) (qOut := none) (lhs := fun st => (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inl .Announce))) _ (fun ⟨s1, s2⟩ => by
      have h0 := (idealSys n m k ℓ t).step_written (.inr (.inl .Announce)) q ⟨s1, s2⟩
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
      cases s1; rw [post_secure.sim.handle__part_mm_E_Announce.eq_def] at h0; exact h0)]
    dsimp only [MDIRunIdealBuf, bufHandle]
    simp only [HProg.eval_bind, HProg.eval_pure]
    refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
    rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
      announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
    dsimp only [runInv] at hr
    rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
    cases measured
    · simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle]
      cases announced <;> cases passArmed <;>
        (simp only [Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true,
           Bool.true_and, Bool.false_and, Bool.and_false, ↓reduceIte, HProg.eval_pure,
           mapBufToIdeal, Bool.false_eq_true];
         rw [tensor_writeQ_measOrSample2];
         refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_);
         dsimp_ideal;
         eval_ideal [mkIdealState, MDI_MEAS.handle_E_Announce.eq_def];
         simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl)
    · have hann : announced.isSome = true := hmsA rfl
      cases announced
      · cases hann
      · simp only [↓reduceIte, runBothHandle, Option.isNone_some, Bool.false_and,
          Bool.false_eq_true, HProg.eval_pure, mapBufToIdeal]
        dsimp_ideal
        eval_ideal [mkIdealState, MDI_MEAS.handle_E_Announce.eq_def]
        simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
  · -- `Pass`
    cases q
    rw [hwrap]
    simp_rw [besideR_step_catchup (A := Unit) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inl .Pass))) _ (fun ⟨s1, s2⟩ => by
      have h0 := (idealSys n m k ℓ t).step_written (.inr (.inl .Pass)) () ⟨s1, s2⟩
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
      cases s1; rw [post_secure.sim.handle__part_mm_E_Pass.eq_def] at h0; exact h0)]
    dsimp only [MDIRunIdealBuf, bufHandle]
    simp only [HProg.eval_bind, HProg.eval_pure]
    refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
    rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
      announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
    dsimp only [runInv] at hr
    rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
    cases measured
    · simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle]
      cases aliceSent <;> cases takenA <;> cases passArmed <;> cases announced <;>
        (simp only [Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true,
           Bool.and_false, Bool.and_true, ↓reduceIte, HProg.eval_pure,
           mapBufToIdeal, Bool.false_eq_true];
         rw [tensor_writeQ_measOrSample2];
         refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_);
         dsimp_ideal;
         eval_ideal [mkIdealState, MDI_MEAS.handle_E_Pass.eq_def];
         simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl)
    · have hann : announced.isSome = true := hmsA rfl
      cases announced
      · cases hann
      · simp only [↓reduceIte, runBothHandle, Option.isNone_some, Bool.and_false,
          Bool.false_eq_true, HProg.eval_pure, mapBufToIdeal]
        dsimp_ideal
        eval_ideal [mkIdealState, MDI_MEAS.handle_E_Pass.eq_def]
        simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl

set_option maxHeartbeats 1600000 in
/-- Step simulation for authenticated channel adversarial ports (`ab`, `ba`, `vb`). -/
private theorem idealSim_port_EAuth (n m k ℓ t : ℕ)
    (ea : ((QIface.ofCIface (AUTH1.E (C := QSys) (AliceMsg n m k ℓ t))).sum
      ((QIface.ofCIface (AUTH1_BA.E (C := QSys) (BobMsg n))).sum
        (QIface.ofCIface (AUTH1_BA.E (C := QSys) Bool)))).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr ea)))
    (b : BufState n m k ℓ t) (hb : bufInv b) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr ea))
    letI := (PostI n m k ℓ t).canA (.inr (.inr ea))
    ((MDIRunIdealBuf n m k ℓ t).handle (.inr (.inr ea)) q b).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inr (.inr ea))) ⊗ₘ
        mapBufToIdeal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inr (.inr ea))) ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫
      (idealSys n m k ℓ t).stepM (.inr (.inr ea)) := by
  let _ := (PostI n m k ℓ t).canQ (.inr (.inr ea))
  let _ := (PostI n m k ℓ t).canA (.inr (.inr ea))
  have hwrap : ∀ {D : QSys}
      (step : packQ (C := QSys) ((PostI n m k ℓ t).Q (.inr (.inr ea))) none ⊗
        AC.reg QSys (idealSys n m k ℓ t).S ⊗ (idealSys n m k ℓ t).Q ⟶ D),
      (writeQ (C := QSys) q none ⊗ₘ mapBufToIdeal n m k ℓ t b) ≫ step =
        if b.run.measured then
          (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ idealUnit n m k ℓ t)) ≫
            ((writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b b.run.x b.run.y) (idealSys n m k ℓ t).Q) ≫ step)
        else
          (λ_ (Qubits n ⊗ Qubits n)).hom ≫
            measOrSample2 b.run.takenA b.run.takenB b.run.θ b.run.θ' (fun x y =>
              ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ idealUnit n m k ℓ t)) ≫
                ((writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b x y) (idealSys n m k ℓ t).Q) ≫ step)) := by
    intro D step
    cases hm : b.run.measured
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mapBufToIdeal_rhs_unmeas _ _ hm]
    · simp only [↓reduceIte]
      rw [mapBufToIdeal_rhs_meas _ _ hm]
      exact congrArg (· ≫ (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkIdealState b b.run.x b.run.y) (idealSys n m k ℓ t).Q) ≫ step)
        (idealQ_unique _ _)
  rcases ea with eab | eba | evb
  · -- `ab.Read` / `ab.Deliver`
    cases eab
    · -- `ab.Read`
      cases q
      rw [hwrap]
      simp_rw [besideR_step_catchup (A := Option (AliceMsg n m k ℓ t)) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inr (.inl .Read)))) _ (fun ⟨s1, s2⟩ => by
        have h0 := (idealSys n m k ℓ t).step_written (.inr (.inr (.inl .Read))) () ⟨s1, s2⟩
        dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
        cases s1; rw [post_secure.sim.handle__part__part_ab_E_Read.eq_def] at h0; exact h0)]
      dsimp only [MDIRunIdealBuf, bufHandle]
      simp only [HProg.eval_bind, HProg.eval_pure]
      refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
      rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
        announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
      dsimp only [runInv] at hr
      rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases measured
      · have han0 : answered = false := by cases answered; rfl; exact Bool.noConfusion (hbaM (hanAB rfl).2)
        subst han0
        simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle, HProg.eval_pure, mapBufToIdeal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · cases answered <;>
          (simp only [↓reduceIte, runBothHandle, HProg.eval_pure, mapBufToIdeal, RunState.msg];
           dsimp_ideal; eval_ideal [mkIdealState];
           simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl)
    · -- `ab.Deliver`
      cases q
      rw [hwrap]
      simp_rw [besideR_step_catchup (A := Unit) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inr (.inl .Deliver)))) _ (fun ⟨s1, s2⟩ => by
        have h0 := (idealSys n m k ℓ t).step_written (.inr (.inr (.inl .Deliver))) () ⟨s1, s2⟩
        dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
        cases s1; rw [post_secure.sim.handle__part__part_ab_E_Deliver.eq_def] at h0; exact h0)]
      dsimp only [MDIRunIdealBuf, bufHandle]
      simp only [HProg.eval_bind, HProg.eval_pure]
      refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
      rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
        announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
      dsimp only [runInv] at hr
      rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases measured
      · have han0 : answered = false := by cases answered; rfl; exact Bool.noConfusion (hbaM (hanAB rfl).2)
        have hab0 : abDelivered = false := by cases abDelivered; rfl; exact Bool.noConfusion (han0.symm.trans (habAn rfl))
        subst han0; subst hab0
        simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle, Bool.or_false,
          HProg.eval_pure, mapBufToIdeal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · cases answered <;> cases abDelivered
        · simp only [↓reduceIte, runBothHandle, Bool.or_false, HProg.eval_pure, mapBufToIdeal]
          dsimp_ideal; eval_ideal [mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
        · exfalso; exact Bool.noConfusion (habAn rfl)
        · simp only [↓reduceIte, runBothHandle, Bool.or_true, HProg.eval_pure, mapBufToIdeal]
          dsimp_ideal; eval_ideal [mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
        · simp only [↓reduceIte, runBothHandle, Bool.or_true, HProg.eval_pure, mapBufToIdeal]
          dsimp_ideal; eval_ideal [mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
  · -- `ba.Read` / `ba.Deliver`
    cases eba
    · -- `ba.Read`
      cases q
      rw [hwrap]
      simp_rw [besideR_step_catchup (A := Option (BobMsg n)) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inr (.inr (.inl .Read))))) _ (fun ⟨s1, s2⟩ => by
        have h0 := (idealSys n m k ℓ t).step_written (.inr (.inr (.inr (.inl .Read)))) () ⟨s1, s2⟩
        dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
        cases s1; rw [post_secure.sim.handle__part__part__part_ba_E_Read.eq_def] at h0; exact h0)]
      dsimp only [MDIRunIdealBuf, bufHandle]
      simp only [HProg.eval_bind, HProg.eval_pure]
      refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
      rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
        announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
      cases measured
      · simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle, HProg.eval_pure, mapBufToIdeal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · simp only [↓reduceIte, runBothHandle, HProg.eval_pure, mapBufToIdeal]
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
    · -- `ba.Deliver`
      cases q
      rw [hwrap]
      simp_rw [besideR_step_catchup (A := Unit) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inr (.inr (.inl .Deliver))))) _ (fun ⟨s1, s2⟩ => by
        have h0 := (idealSys n m k ℓ t).step_written (.inr (.inr (.inr (.inl .Deliver)))) () ⟨s1, s2⟩
        dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
        cases s1; rw [post_secure.sim.handle__part__part__part_ba_E_Deliver.eq_def] at h0; exact h0)]
      dsimp only [MDIRunIdealBuf, bufHandle]
      simp only [HProg.eval_bind, HProg.eval_pure]
      refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
      rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
        announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
      dsimp only [runInv] at hr
      rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases measured
      · have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
        subst hba0
        simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle, Bool.or_false,
          HProg.eval_pure, mapBufToIdeal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · simp only [↓reduceIte, runBothHandle, Bool.or_true, HProg.eval_pure, mapBufToIdeal]
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
  · -- `vb.Read` / `vb.Deliver`
    cases evb
    · -- `vb.Read`
      cases q
      rw [hwrap]
      simp_rw [besideR_step_catchup (A := Option Bool) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inr (.inr (.inr .Read))))) _ (fun ⟨s1, s2⟩ => by
        have h0 := (idealSys n m k ℓ t).step_written (.inr (.inr (.inr (.inr .Read)))) () ⟨s1, s2⟩
        dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
        cases s1; rw [post_secure.sim.handle__part__part__part_vb_E_Read.eq_def] at h0; exact h0)]
      dsimp only [MDIRunIdealBuf, bufHandle]
      simp only [HProg.eval_bind, HProg.eval_pure]
      refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
      rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
        announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
      dsimp only [runInv] at hr
      rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases measured
      · have hjd0 : judged = false := by cases judged; rfl; exact Bool.noConfusion (hjdMAb rfl).1
        subst hjd0
        simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle, HProg.eval_pure, mapBufToIdeal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · cases judged <;>
          (simp only [↓reduceIte, runBothHandle, HProg.eval_pure, mapBufToIdeal,
             RunState.pass, RunState.finish, RunState.msg];
           dsimp_ideal; eval_ideal [mkIdealState];
           simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl)
    · -- `vb.Deliver`
      cases q
      rw [hwrap]
      simp_rw [besideR_step_catchup (A := Unit) (qOut := none) (lhs := fun st => (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) st (idealSys n m k ℓ t).Q) ≫ (idealSys n m k ℓ t).stepM (.inr (.inr (.inr (.inr .Deliver))))) _ (fun ⟨s1, s2⟩ => by
        have h0 := (idealSys n m k ℓ t).step_written (.inr (.inr (.inr (.inr .Deliver)))) () ⟨s1, s2⟩
        dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys] at h0
        cases s1; rw [post_secure.sim.handle__part__part__part_vb_E_Deliver.eq_def] at h0; exact h0)]
      dsimp only [MDIRunIdealBuf, bufHandle]
      simp only [HProg.eval_bind, HProg.eval_pure]
      refine idealSim_catchup b hb _ _ fun r hr hstA hstB => ?_
      rcases r with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
        announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
      dsimp only [runInv] at hr
      rcases hr with ⟨htA, htB, hpA, hpAt, hmsS, hmsA, hbaM, hanAB, habAn, hjdMAb, hvbJ, hpAm, hmsP⟩
      cases measured
      · have hjd0 : judged = false := by cases judged; rfl; exact Bool.noConfusion (hjdMAb rfl).1
        have hvb0 : vbDelivered = false := by cases vbDelivered; rfl; exact Bool.noConfusion (hjd0.symm.trans (hvbJ rfl))
        subst hjd0; subst hvb0
        simp only [Bool.false_eq_true, ↓reduceIte, runBothHandle, Bool.or_false,
          HProg.eval_pure, mapBufToIdeal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr fun x₀ y₀ => ?_)
        dsimp_ideal; eval_ideal [mkIdealState]
        simp only [← Category.assoc]; apply eq_ideal_unmeas_any; rfl; rfl
      · cases judged <;> cases vbDelivered
        · simp only [↓reduceIte, runBothHandle, Bool.or_false, HProg.eval_pure, mapBufToIdeal]
          dsimp_ideal; eval_ideal [mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
        · exfalso; exact Bool.noConfusion (hvbJ rfl)
        · simp only [↓reduceIte, runBothHandle, Bool.or_true, HProg.eval_pure, mapBufToIdeal]
          dsimp_ideal; eval_ideal [mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl
        · simp only [↓reduceIte, runBothHandle, Bool.or_true, HProg.eval_pure, mapBufToIdeal]
          dsimp_ideal; eval_ideal [mkIdealState]
          simp only [← Category.assoc]; apply eq_ideal_meas_any; rfl; rfl

/-- Exact `0`-error simulation `MDIRunIdealBuf ⟶ idealSys`. -/
def bufToIdealHomOn (n m k ℓ t : ℕ) :
    AC.Resource.HomOn (MDIRunIdealBuf n m k ℓ t).res (idealSys n m k ℓ t).res :=
  HSystem.hom_of_inv_both (MDIRunIdealBuf n m k ℓ t) (idealSys n m k ℓ t)
    bufInv (defaultBufState n m k ℓ t) (by simp [defaultBufState, bufInv, runInv])
    (mapBufToIdeal n m k ℓ t)
    (bufInv_init n m k ℓ t)
    (idealSim_init n m k ℓ t)
    (fun j q b hb => ⟨bufInv_step n m k ℓ t j q b hb, by
      rcases j with h | (em | ea)
      · exact idealSim_port_H n m k ℓ t h q b hb
      · exact idealSim_port_EM n m k ℓ t em q b hb
      · exact idealSim_port_EAuth n m k ℓ t ea q b hb⟩)

/-- Every distinguisher observes the exact same probability on the ideal world of `post_secure`
and on `MDIRunBoth .ideal`. -/
theorem obs_ideal_eq_both (n m k ℓ t : ℕ)
    (D : AC.Distinguisher ((KeyH ℓ).iface ⊕ᵢ EPostIface n m k ℓ t)) :
    (AC.attach D (AC.attach (AC.Converter.parR (KeyH ℓ).iface (idealSimConv n m k ℓ t))
      (KEY_ABORT (C := QSys) (Bits ℓ)).toRes)).obs =
    (AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
  let hI := (bufToIdealHomOn n m k ℓ t).restrict (postRel n m k ℓ t)
  let hR := (bufToRunHomOn n m k ℓ t).restrict (postRel n m k ℓ t)
  have h1 : (AC.attach D (AC.attach (AC.Converter.parR (KeyH ℓ).iface (idealSimConv n m k ℓ t))
        (KEY_ABORT (C := QSys) (Bits ℓ)).toRes)).obs =
      (AC.attach D ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    ((idealFusedHom n m k ℓ t).under D).obs_eq.symm
  have h2 : (AC.attach D ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((MDIRunIdealBuf n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    (hI.normalHom.under D).obs_eq.symm.trans (hI.normalSelf.under D).obs_eq
  have h3 : (AC.attach D ((MDIRunIdealBuf n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    (hR.normalSelf.under D).obs_eq.symm.trans (hR.normalHom.under D).obs_eq
  exact h1.trans (h2.trans h3)

end

end ACMDIQKD.PostRunIdeal

