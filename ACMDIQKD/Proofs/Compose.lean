/-
# End-to-end composition: MDI-QKD + One-Time Pad → Secure Channel (`SEC_ABORT`)

Composes two independently proved constructions from separate crates without copying a single line
of spec or proof:

1. **`ACMDIQKD.mdi_qkd_secure_from_assumptions`** (`ac-mdi-qkd`): constructs `ACStd.KEY_ABORT (Bits ℓ)`
   from `[ MDI_RELAY n, [ AUTH1 (AliceMsg), [ AUTH1_BA (BobMsg), AUTH1_BA Bool ] ] ]` in `QSys` with
   availability error `honestAbort n m k` and security error `qkdEps m k ℓ t ν`.
2. **`ACOtp.Lang.otp_abort_secure_holds`** (`ac-otp`, model-generic over `[ClassicalKernels C]`):
   instantiated at `C := QSys` and `G := Bits ℓ` (with `ACQKD.bitsAddCommGroup ℓ`), constructs
   `ACStd.SEC_ABORT (Bits ℓ)` from `[ KEY_ABORT (Bits ℓ), AUTH1 (Bits ℓ) ]` at error `0`.
-/
import ACMDIQKD.Proofs.Post
import ACOtp.Lang

open AcSpec ACLang ACStd ACQKD ACQuantum ACQuantum.BB84 ACQuantum.QSys

namespace ACMDIQKD

noncomputable section

/-- The assumed resources of MDI-QKD: one untrusted measurement relay and three one-shot
authenticated channels. -/
abbrev mdiAssumed (n m k ℓ t : ℕ) :=
  (MDI_RELAY n).pair
    ((AUTH1 (C := QSys) (AliceMsg n m k ℓ t)).pair
      ((AUTH1_BA (C := QSys) (BobMsg n)).pair (AUTH1_BA (C := QSys) Bool)))

/-- The full MDI-QKD protocol converter (`qlayer` framed beside the authenticated channels,
followed by `post`). -/
abbrev mdiProto (n m k ℓ t : ℕ) :=
  ((qlayer n).par
    (AC.Converter.id
      ((AUTH1.H (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
        ((AUTH1_BA.H (C := QSys) (BobMsg n)).iface ⊕ᵢ
          (AUTH1_BA.H (C := QSys) Bool).iface)))).comp
    (post n m k ℓ t)

/-- **MDI-QKD + One-Time Pad constructs `ACStd.SEC_ABORT (Bits ℓ)`** against arbitrary quantum
distinguishers, directly composing `mdi_qkd_secure_from_assumptions` (`ac-mdi-qkd`) with the
model-generic `ACOtp.Lang.otp_abort_secure_holds` (`ac-otp`, instantiated at `C := QSys`,
`G := Bits ℓ`), assuming only `ACQuantum.UncertaintyRelation`. -/
theorem mdi_qkd_otp_secure_from_assumptions
    (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    letI : AddCommGroup (Bits ℓ) := ACQKD.bitsAddCommGroup ℓ
    ∃ (βR : AC.Converter _ (deliverSecAbort.out (C := QSys) (Bits ℓ)).iface)
      (σ : AC.Converter (SEC_ABORT.E (C := QSys) (Bits ℓ)).iface _),
    AC.Constructs
      ((mdiAssumed n m k ℓ t).pair (AUTH1 (C := QSys) (Bits ℓ)))
      (((mdiProto n m k ℓ t).par (AC.Converter.id (AUTH1.H (C := QSys) (Bits ℓ)).iface)).comp
        (ACOtp.Lang.otp_abort (C := QSys) (Bits ℓ)))
      (SEC_ABORT (C := QSys) (Bits ℓ))
      βR
      (deliverSecAbort (C := QSys) (Bits ℓ))
      σ
      (fun _ => honestAbort n m k)
      (fun _ => qkdEps m k ℓ t ν) := by
  let : AddCommGroup (Bits ℓ) := ACQKD.bitsAddCommGroup ℓ
  have hmdi := mdi_qkd_secure_from_assumptions n m k ℓ t hν0 hν1 hEUR
  have hotp := ACOtp.Lang.otp_abort_secure_holds (C := QSys) (Bits ℓ)
  have hframe := hmdi.frame (AUTH1 (C := QSys) (Bits ℓ)) (deliver1 (C := QSys) (Bits ℓ))
    (𝒟a := Set.univ) (𝒟s := Set.univ)
  have hret := ACLang.ConstructsAgainst.retarget hframe
    (ACOtp.Lang.otp_abort_secure.zeta (C := QSys) (Bits ℓ)) (𝒟a' := Set.univ)
  have hseq := hret.seq hotp (𝒟a := Set.univ) (𝒟s := Set.univ)
  exact ⟨_, _, hseq.mono Set.Subset.rfl Set.Subset.rfl
    (fun _ _ => by simp) (fun _ _ => by simp)⟩

end

/-- info: 'ACMDIQKD.mdi_qkd_otp_secure_from_assumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mdi_qkd_otp_secure_from_assumptions

end ACMDIQKD
