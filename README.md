# ac-mdi-qkd

**Measurement-Device-Independent QKD (MDI-QKD, Lo–Curty–Qi 2012)** in the AC DSL:
from an untrusted central Bell-measurement relay `ACMDIQKD.MDI_RELAY n` and authenticated classical
channels (`ACStd.{AUTH1, AUTH1_BA}`), MDI-QKD builds a secret key `ACStd.KEY_ABORT (Bits ℓ)` and
composes directly with `ACOtp.Lang.otp_abort` to build `ACStd.SEC_ABORT (Bits ℓ)`. Written in
[`ac-lang`](../ac-lang), read in the quantum model [`ac-quantum`](../ac-quantum), and built
maximally on top of reusable QKD machinery in [`ac-qkd`](../ac-qkd).

**Status: complete.** All security and availability theorems are proved end to end, standard Lean
axioms only (`[propext, Classical.choice, Quot.sound]`), from one named hypothesis:
`ACQuantum.UncertaintyRelation` (the sole remaining quantum-information assumption in
`ac-quantum`; the other six TL17 hypotheses and the Serfling sampling bound are already discharged
unconditionally).

In MDI-QKD, both Alice and Bob prepare random BB84 states and send their `n`-qubit registers to an
untrusted central relay Charlie (`MDI_RELAY n`). Honestly, Charlie performs a joint `n`-qubit Bell
measurement (`ACMDIQKD.bellMeasN`) and broadcasts the Bell-state outcomes `(b, a) ∈ Bits n × Bits n`;
adversarially, Eve may steal either or both qubit registers (`TakeA`, `TakeB`), perform any joint
quantum operation with her memory, and announce arbitrary classical `(b, a)`. Bob applies the
corresponding Pauli bit-flip correction (`mdiFlip y θ' b a`) before sifting, parameter estimation,
privacy amplification, and key confirmation.

## The protocol

```lean
claim qlayer_secure :
  [ relay : MDI_RELAY n ]  -[ qlayer, 0 ]->  mm : MDI_MEAS n

claim post_secure :
  [ mm : MDI_MEAS n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ post, (ε) ]->  key : KEY_ABORT (Bits ℓ)
    available within (honestAbort n m k)

protocol mdi_qkd := qlayer_secure on relay ; post_secure

claim mdi_qkd_secure :
  [ relay : MDI_RELAY n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ mdi_qkd ]->  key : KEY_ABORT (Bits ℓ)
```

and the headline theorems (`ACMDIQKD/Proofs/Post.lean` and `ACMDIQKD/Proofs/Compose.lean`):

```lean
theorem mdi_qkd_secure_from_assumptions (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    mdi_qkd_secure.statement n m k ℓ t (ACQKD.qkdEps m k ℓ t ν)
-- qkdEps = 2^-t (authentication) + epsPA (privacy amplification) + 2·epsPE (parameter estimation)
-- depends on axioms: [propext, Classical.choice, Quot.sound]

-- Composing MDI-QKD directly with ac-otp's model-generic `otp_abort` builds `ACStd.SEC_ABORT (Bits ℓ)`:
theorem mdi_qkd_otp_secure_from_assumptions (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) : ...
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Architecture and reuse

Using the entanglement-swapping / time-reversed EPR equivalence proved in `ACMDIQKD/BellN.lean`,
prepare-and-measure BB84 state preparation into the untrusted relay `MDI_RELAY n` purifies to a
two-register EPR model (`MDIRunBoth`), allowing the classical post-processing, correctness, secrecy,
and availability proofs to delegate directly to `ac-qkd`:

| | Files |
|---|---|
| **Bell measurement & swapping** | [`ACMDIQKD/BellN.lean`](ACMDIQKD/BellN.lean): `n`-qubit Bell measurement (`bellMeasN`), bitwise Pauli (`pauliN`), Pauli–BB84 commutation, and entanglement swapping (`eprN_bellMeasN`) |
| **Specification** | [`ACMDIQKD/Specs.lean`](ACMDIQKD/Specs.lean): `MDI_RELAY`, `MDI_MEAS`, `qlayer`, `post`, `mdi_qkd`, built on `ACQKD.{Messages, PrivacyAmp, Sifting}` and `ACStd.{KEY_ABORT, AUTH1, AUTH1_BA}` |
| **Quantum layer** | [`ACMDIQKD/Proofs/QLayer.lean`](ACMDIQKD/Proofs/QLayer.lean) (`qlayer_secure_holds`, error `0`, availability `0`) |
| **Real ↔ Run ↔ Ideal** | [`ACMDIQKD/Proofs/PostRun.lean`](ACMDIQKD/Proofs/PostRun.lean) (`obs_real_eq_both`, error `0`), [`ACMDIQKD/Proofs/PostRunIdeal.lean`](ACMDIQKD/Proofs/PostRunIdeal.lean) (`obs_ideal_eq_both`, error `0`) |
| **Correctness** | [`ACMDIQKD/Proofs/PostCorrect.lean`](ACMDIQKD/Proofs/PostCorrect.lean) (`dist_run_real_mid`, error `2^{-t}`, via `ACQKD.PostEngine` + `ACQKD.KeyConfirm`) |
| **Secrecy** | [`ACMDIQKD/Proofs/PostSecrecy.lean`](ACMDIQKD/Proofs/PostSecrecy.lean) (`dist_run_mid_ideal`, error `epsPA + 2·epsPE`, delegated to `ACQKD.SiftSecrecy.{stepMM_measAB_block, half_traceNorm_sifted_emit_le}`) |
| **Availability** | [`ACMDIQKD/Proofs/PostAvail.lean`](ACMDIQKD/Proofs/PostAvail.lean) (`post_available`, error `honestAbort n m k`, via `ACQKD.StdHsys.AvailMid`) |
| **Headline & composition** | [`ACMDIQKD/Proofs/Post.lean`](ACMDIQKD/Proofs/Post.lean) (`post_secure_of`, `mdi_qkd_secure_from_assumptions`), [`ACMDIQKD/Proofs/Compose.lean`](ACMDIQKD/Proofs/Compose.lean) (`mdi_qkd_otp_secure_from_assumptions`: MDI-QKD + `ACOtp.Lang.otp_abort` → `ACStd.SEC_ABORT`) |

## Building

```
./build.sh        # fetches Mathlib & Physlib caches on first run, shows only diagnostics
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first — `physlib` (via `ac-quantum`) imports `Mathlib` in full, so without the
cache Lake will compile all of Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84,  ac-e91,  ac-mdi-qkd
```

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
