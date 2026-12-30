/-
# End-to-end MDI-QKD security (`post_secure_of` and `mdi_qkd_secure_from_assumptions`)

Assembles the full Constructive Cryptography security proof of Measurement-Device-Independent QKD
(Lo–Curty–Qi 2012) over an untrusted measurement relay `ACMDIQKD.MDI_RELAY n`:

1. **Quantum layer (`qlayer_secure`)**: `ACMDIQKD.QLayer.qlayer_secure_holds` (`0` error).
2. **Post-processing (`post_secure`)**:
   * **Availability** (`PostAvail.post_available`): real and ideal benign worlds are within
     `honestAbort n m k`.
   * **Security** (`post_secure_of`):
     - `Real ↔ MDIRun .real ↔ MDIRunBoth .real` (`0` error, `PostRun.obs_real_eq_run`, `obs_run_eq_both`)
     - `MDIRunBoth .real ≈[2^{-t}] MDIRunBoth .mid` (`PostCorrect.dist_run_real_mid`)
     - `MDIRunBoth .mid ≈[ε_pa + 2·ε_pe] MDIRunBoth .ideal` (`PostSecrecy.dist_run_mid_ideal`)
     - `MDIRunBoth .ideal ↔ Ideal` (`0` error, `PostRunIdeal.obs_ideal_eq_both`)
3. **Composition (`mdi_qkd_secure_from_assumptions`)**: via `mdi_qkd_secure_of`.

The sole remaining hypothesis is the entropic uncertainty relation (`ACQuantum.UncertaintyRelation`);
`#print axioms` checks that ONLY the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) are used.
-/
import ACMDIQKD.Proofs.QLayer
import ACMDIQKD.Proofs.PostRun
import ACMDIQKD.Proofs.PostRunIdeal
import ACMDIQKD.Proofs.PostCorrect
import ACMDIQKD.Proofs.PostSecrecy
import ACMDIQKD.Proofs.PostAvail
import ACQuantum.Sampling
import ACQuantum.SmoothToolkit

open ACQKD ACMDIQKD.PostRun ACMDIQKD.PostRunIdeal ACMDIQKD.PostCorrect ACMDIQKD.PostSecrecy ACMDIQKD.PostAvail

namespace ACMDIQKD

noncomputable section

/-- **Classical post-processing security (`post_secure`)**: constructs `KEY_ABORT (Bits ℓ)` from
`[MDI_MEAS n, [AUTH1, [AUTH1_BA, AUTH1_BA]]]` available within `honestAbort n m k` and secure
within `qkdEps m k ℓ t ν`, from the sole remaining hypothesis `ACQuantum.UncertaintyRelation`. -/
theorem post_secure_of
    (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    post_secure.statement n m k ℓ t (qkdEps m k ℓ t ν) where
  availability := post_available n m k ℓ t
  security := by
    intro D _
    rw [AC.dist, obs_real_eq_both n m k ℓ t D]
    have hId : AC.obs
        (((ACStd.KEY_ABORT (ACQuantum.BB84.Bits ℓ)).comp
          (AC.Converter.parR (KeyH ℓ).iface (idealSimConv n m k ℓ t))).comp D) =
        (AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
      rw [AC.obs_comp, AC.toRes_comp]
      exact obs_ideal_eq_both n m k ℓ t D
    rw [hId]
    let D' : AC.Distinguisher (PostI n m k ℓ t).iface :=
      (AC.Converter.relay (postRel n m k ℓ t)).comp D
    have hD : ∀ (R : AC.Resource (PostI n m k ℓ t).iface),
        (AC.attach D (R.restrict (postRel n m k ℓ t))).obs = (AC.attach D' R).obs := fun R =>
      ((AC.attachRelayIso (postRel n m k ℓ t) R).symm.under D).obs_eq.trans
        (AC.attachCompIso (AC.Converter.relay (postRel n m k ℓ t)) D R).symm.obs_eq
    have hcorr :
        |(AC.attach D ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((MDIRunBoth .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| ≤
        (2 : ℝ) ^ (-(t : ℤ)) := by
      rw [hD, hD]
      exact dist_run_real_mid n m k ℓ t D'
    have hsec := dist_run_mid_ideal n m k ℓ t
      (ACQuantum.QIFacts.ofUncertainty hEUR) ACQuantum.samplingBound_holds hν0 hν1 D
    have htri :
        |(AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| ≤
        |(AC.attach D ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((MDIRunBoth .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| +
        |(AC.attach D ((MDIRunBoth .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| := by
      rw [abs_sub_comm
        (AC.attach D ((MDIRunBoth .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs]
      exact abs_sub_le _ _ _
    change _ ≤ (2 : ℝ) ^ (-(t : ℤ)) + epsPA m ℓ t ν + 2 * epsPE m k ν
    linarith

/-- **Full MDI-QKD security (`mdi_qkd_secure`)**: composes `qlayer_secure_holds` and `post_secure_of`
via `mdi_qkd_secure_of`, constructing `KEY_ABORT (Bits ℓ)` from
`[MDI_RELAY n, [AUTH1, [AUTH1_BA, AUTH1_BA]]]`, assuming only `ACQuantum.UncertaintyRelation`. -/
theorem mdi_qkd_secure_from_assumptions
    (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    mdi_qkd_secure.statement n m k ℓ t (qkdEps m k ℓ t ν) :=
  mdi_qkd_secure_of n m k ℓ t (qkdEps m k ℓ t ν)
    (ACMDIQKD.QLayer.qlayer_secure_holds n)
    (post_secure_of n m k ℓ t hν0 hν1 hEUR)

end

/-- info: 'ACMDIQKD.mdi_qkd_secure_from_assumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mdi_qkd_secure_from_assumptions

end ACMDIQKD
