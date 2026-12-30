/-
# Measurement-Device-Independent QKD (MDI-QKD, Lo–Curty–Qi 2012), specified

Constructive Cryptography specification of **MDI-QKD** in `ACQuantum.QSys`: from an **untrusted
central Bell-measurement relay** (`MDI_RELAY n`) and **authenticated classical channels**
(`ACStd.AUTH1`, `ACStd.AUTH1_BA`), the `mdi_qkd` protocol **constructs a secret key**
(`ACStd.KEY_ABORT (Bits ℓ)`).

Everything protocol-agnostic — `AUTH1`, `AUTH1_BA`, `KEY_ABORT`, `deliver1`, `deliver1BA`,
`releaseKey`, `AliceMsg`, `BobMsg`, `aliceMsg`, `aliceKey`, `bobFinish`, `honestAbort` — is
imported directly from `ac-std` and `ac-qkd`. Because `mdi_qkd` builds `ACStd.KEY_ABORT (Bits ℓ)`
directly, it composes with `ACOtp.Lang.otp_abort` to build `ACStd.SEC_ABORT (Bits ℓ)`.
-/
import ACLang
import ACStd
import ACQuantum
import ACQKD
import ACMDIQKD.BellN

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQKD ACMDIQKD CategoryTheory MonoidalCategory

noncomputable section

namespace ACMDIQKD

model ACQuantum.QSys

set_option acspec.hybrid true

/-! ## Untrusted central Bell-measurement relay (`MDI_RELAY`) -/

resource MDI_RELAY (n : ℕ) where
  -- An untrusted central measurement relay (Charlie) for `n`-qubit MDI-QKD.
  -- Alice and Bob each send `n` qubits to the relay. Adversarially, Eve takes both registers
  -- (`TakeA`, `TakeB`), performs any joint quantum operation, and announces classical Bell outcomes
  -- `Announce (b, a)`. Honestly (`Pass`), Charlie performs `bellMeasN n` on `(wireA, wireB)` and
  -- delivers the resulting `(b, a)` to Bob.
  interface A : Send (Qubits n) => Sent
  interface B
    Send (Qubits n) => Got (Option (Bits n × Bits n))
    Poll            => Got (Option (Bits n × Bits n))
  interface E
    TakeA                     => Taken (Bool × Qubits n)
    TakeB                     => Taken (Bool × Qubits n)
    Announce (Bits n × Bits n) => Done
    Pass                      => Done

  state sentA     : Bool                      := false
  state sentB     : Bool                      := false
  state takenA    : Bool                      := false
  state takenB    : Bool                      := false
  state passArmed : Bool                      := false
  state announced : Option (Bits n × Bits n)  := none
  state wireA     : Qubits n                  := vacuum n
  state wireB     : Qubits n                  := vacuum n

  rule sendA: on A.Send q requires not sentA do
    drop wireA
    wireA := q
    sentA := true
    reply A.Sent
  rule sendAAgain: on A.Send q do
    drop q
    reply A.Sent
  rule sendBHonest: on B.Send q requires not sentB and passArmed and announced is none do
    sentB := true
    takenA := true
    takenB := true
    freshA <- vacuum n
    let qA := wireA
    wireA := freshA
    ba <- bellMeasN n qA q
    announced := some ba
    reply B.Got (some ba)
  rule sendB: on B.Send q requires not sentB do
    drop wireB
    wireB := q
    sentB := true
    reply B.Got announced
  rule sendBAgain: on B.Send q do
    drop q
    reply B.Got announced
  rule pollBHonest: on B.Poll requires sentB and not takenB and passArmed and announced is none do
    takenA := true
    takenB := true
    freshA <- vacuum n
    freshB <- vacuum n
    let qA := wireA
    let qB := wireB
    wireA := freshA
    wireB := freshB
    ba <- bellMeasN n qA qB
    announced := some ba
    reply B.Got (some ba)
  rule pollB: on B.Poll do
    reply B.Got announced
  rule takeA: on E.TakeA requires sentA and not takenA and not passArmed and announced is none do
    takenA := true
    fresh <- vacuum n
    let w := wireA
    wireA := fresh
    reply E.Taken (true, w)
  rule takeANothing: on E.TakeA do
    w <- vacuum n
    reply E.Taken (false, w)
  rule takeB: on E.TakeB requires sentB and not takenB and announced is none do
    takenB := true
    fresh <- vacuum n
    let w := wireB
    wireB := fresh
    reply E.Taken (true, w)
  rule takeBNothing: on E.TakeB do
    w <- vacuum n
    reply E.Taken (false, w)
  rule announce: on E.Announce ba requires announced is none and not passArmed do
    announced := some ba
    reply E.Done
  rule announceAgain: on E.Announce _ba do
    reply E.Done
  rule pass: on E.Pass requires sentA and not takenA and not passArmed and announced is none do
    passArmed := true
    reply E.Done
  rule passNothing: on E.Pass do
    reply E.Done

-- Nobody attacking: Charlie honestly performs the Bell-state measurement once Alice has sent.
blocking forwardMDI (n : ℕ) for E of MDI_RELAY n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

/-! ## Intermediate MDI-QKD quantum layer (`MDI_MEAS`) -/

resource MDI_MEAS (n : ℕ) where
  -- Prepare-and-measure MDI-QKD quantum layer: Alice and Bob supply classical `(x, θ)` and `(y, θ')`;
  -- BB84 states are prepared lazily when Eve takes them (`TakeA`, `TakeB`) or when honest Charlie
  -- performs `bellMeasN n` (`Pass`).
  interface A : Prepare (Bits n × Bits n) => Prepared
  interface B
    Prepare (Bits n × Bits n) => Got (Option (Bits n × Bits n))
    Poll                      => Got (Option (Bits n × Bits n))
  interface E
    TakeA                     => Taken (Bool × Qubits n)
    TakeB                     => Taken (Bool × Qubits n)
    Announce (Bits n × Bits n) => Done
    Pass                      => Done

  state prepA     : Option (Bits n × Bits n) := none
  state prepB     : Option (Bits n × Bits n) := none
  state takenA    : Bool                     := false
  state takenB    : Bool                     := false
  state passArmed : Bool                     := false
  state announced : Option (Bits n × Bits n) := none

  rule prepareA: on A.Prepare xθ requires prepA is none do
    prepA := some xθ
    reply A.Prepared
  rule prepareBHonest: on B.Prepare yθ' requires prepB is none and passArmed and announced is none do
    when prepA is none:
      prepB := some yθ'
      reply B.Got none
    prepB := some yθ'
    takenA := true
    takenB := true
    let (x, θ) := prepA value
    let (y, θ') := yθ'
    qA <- prepBB84 x θ
    qB <- prepBB84 y θ'
    ba <- bellMeasN n qA qB
    announced := some ba
    reply B.Got (some ba)
  rule prepareB: on B.Prepare yθ' requires prepB is none do
    prepB := some yθ'
    reply B.Got announced
  rule prepareBAgain: on B.Prepare _yθ' do
    reply B.Got announced
  rule pollBHonest: on B.Poll requires not takenB and passArmed and announced is none do
    when prepB is none:
      reply B.Got none
    when prepA is none:
      reply B.Got none
    takenA := true
    takenB := true
    let (x, θ) := prepA value
    let (y, θ') := prepB value
    qA <- prepBB84 x θ
    qB <- prepBB84 y θ'
    ba <- bellMeasN n qA qB
    announced := some ba
    reply B.Got (some ba)
  rule pollB: on B.Poll do
    reply B.Got announced
  rule takeA: on E.TakeA requires not takenA and not passArmed and announced is none do
    when prepA is none:
      w <- vacuum n
      reply E.Taken (false, w)
    takenA := true
    let (x, θ) := prepA value
    q <- prepBB84 x θ
    reply E.Taken (true, q)
  rule takeANothing: on E.TakeA do
    w <- vacuum n
    reply E.Taken (false, w)
  rule takeB: on E.TakeB requires not takenB and announced is none do
    when prepB is none:
      w <- vacuum n
      reply E.Taken (false, w)
    takenB := true
    let (y, θ') := prepB value
    q <- prepBB84 y θ'
    reply E.Taken (true, q)
  rule takeBNothing: on E.TakeB do
    w <- vacuum n
    reply E.Taken (false, w)
  rule announce: on E.Announce ba requires announced is none and not passArmed do
    announced := some ba
    reply E.Done
  rule announceAgain: on E.Announce _ba do
    reply E.Done
  rule pass: on E.Pass requires prepA is some and not takenA and not passArmed and announced is none do
    passArmed := true
    reply E.Done
  rule passNothing: on E.Pass do
    reply E.Done

-- Nobody attacking: honest Bell-state measurement once Alice has prepared.
blocking forwardMDIM (n : ℕ) for E of MDI_MEAS n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

/-! ## Step 1: the quantum preparation layer (`MDI_RELAY n` → `MDI_MEAS n`) -/

variable (n m k ℓ t : ℕ)

protocol qlayer where
  assumes relay : MDI_RELAY n
  builds mm : MDI_MEAS n

  converter alice at A :=
    on out.Prepare (x, θ) =>
      q <- prepBB84 x θ
      relay.A.Send q
      reply out.Prepared

  converter bob at B :=
    on out.Prepare (y, θ') =>
      q <- prepBB84 y θ'
      r <- relay.B.Send q
      reply out.Got r
    on out.Poll =>
      r <- relay.B.Poll
      reply out.Got r

claim qlayer_secure :
  [ relay : MDI_RELAY n ]  -[ qlayer, 0 ]->  mm : MDI_MEAS n
where
  simulator sim :=
    on out.relay.TakeA =>
      (was, w) <- mm.TakeA
      reply out.relay.Taken (was, w)
    on out.relay.TakeB =>
      (was, w) <- mm.TakeB
      reply out.relay.Taken (was, w)
    on out.relay.Announce ba =>
      mm.Announce ba
      reply out.relay.Done
    on out.relay.Pass =>
      mm.Pass
      reply out.relay.Done

/-! ## Step 2: classical post-processing (`MDI_MEAS n` + auth channels → `KEY_ABORT (Bits ℓ)`) -/

protocol post where
  assumes mm : MDI_MEAS n
  assumes ab : AUTH1 (AliceMsg n m k ℓ t)
  assumes ba : AUTH1_BA (BobMsg n)
  assumes vb : AUTH1_BA Bool
  builds key : KEY_ABORT (Bits ℓ)

  converter alice at A :=
    state x : Bits n <-$ uniform (Bits n)            -- her prepared bits
    state θ : Bits n <-$ uniform (Bits n)            -- her prepared bases
    state π : TestSet m k <-$ uniform (TestSet m k)  -- the test set
    state pa : Seed m ℓ <-$ uniform (Seed m ℓ)       -- privacy amplification seed
    state au : Seed m t <-$ uniform (Seed m t)       -- key-confirmation tag seed
    state aliceSent : Bool := false
    state answered : Bool := false

    on out.Start =>
      when aliceSent: reply out.Started
      aliceSent := true
      mm.A.Prepare (x, θ)
      reply out.Started
    on out.Get =>
      when not aliceSent: reply out.Key none
      heard <- ba.Receive
      when heard is none: reply out.Key none
      let θb := heard value
      when not answered:
        answered := true
        ab.Send (aliceMsg x θ π pa au θb)
      verdict <- vb.Receive
      when verdict is none: reply out.Key none
      when verdict value: reply out.Key (aliceKey x θ π pa θb)
      reply out.Key none

  converter bob at B :=
    state y : Bits n <-$ uniform (Bits n)            -- his prepared bits
    state θ' : Bits n <-$ uniform (Bits n)           -- his prepared bases
    state yCorr : Bits n := fun _ => false           -- Bell-corrected raw bits
    state sentB : Bool := false
    state measured : Bool := false
    state judged : Bool := false

    on out.Start =>
      when measured: reply out.Started
      when not sentB:
        sentB := true
        r <- mm.B.Prepare (y, θ')
        when r is none: reply out.Started
        let (b, a) := r value
        yCorr := mdiFlip y θ' b a
        measured := true
        ba.Send θ'
        reply out.Started
      r <- mm.B.Poll
      when r is none: reply out.Started
      let (b, a) := r value
      yCorr := mdiFlip y θ' b a
      measured := true
      ba.Send θ'
      reply out.Started
    on out.Get =>
      when not measured: reply out.Key none
      heard <- ab.Receive
      when heard is none: reply out.Key none
      let (ok, k) := bobFinish yCorr θ' (heard value)
      when not judged:
        judged := true
        vb.Send ok
      reply out.Key k

/-! ## The claims -/

/-- Control-plane flags of `post_secure.sim`. -/
structure SimFlags where
  aliceSent : Bool := false
  sentB     : Bool := false
  measured  : Bool := false
  baDone    : Bool := false
  answered  : Bool := false
  abDone    : Bool := false
  judged    : Bool := false
  toAlice   : Bool := false
  toBob     : Bool := false
  deriving DecidableEq

derive_can_hold SimFlags

variable (ε : ℝ)

example : Prop := qlayer_secure.statement n

claim post_secure :
  [ mm : MDI_MEAS n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ post, (ε) ]->  key : KEY_ABORT (Bits ℓ)
    available within (honestAbort n m k)
where
  simulator sim uses [ mm : MDI_MEAS n, ab : AUTH1 (AliceMsg n m k ℓ t), ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] :=
    state x : Bits n <-$ uniform (Bits n)
    state θ : Bits n <-$ uniform (Bits n)
    state π : TestSet m k <-$ uniform (TestSet m k)
    state pa : Seed m ℓ <-$ uniform (Seed m ℓ)
    state au : Seed m t <-$ uniform (Seed m t)
    state y : Bits n <-$ uniform (Bits n)
    state θ' : Bits n <-$ uniform (Bits n)
    state yCorr : Bits n := fun _ => false
    state fl : SimFlags := {}

    helper catchup :=
      (sA, gA, sB, gB) <- key.Look
      when sA and not fl.aliceSent:
        fl := { fl with aliceSent := true }
        mm.A.Prepare (x, θ)
      when sB and not fl.measured:
        let wasSentB := fl.sentB
        when not wasSentB:
          fl := { fl with sentB := true }
          r <- mm.B.Prepare (y, θ')
          when r.isSome:
            let (b, a) := r.getD (fun _ => false, fun _ => false)
            yCorr := mdiFlip y θ' b a
            fl := { fl with measured := true }
            ba.Send θ'
        when wasSentB:
          r <- mm.B.Poll
          when r.isSome:
            let (b, a) := r.getD (fun _ => false, fun _ => false)
            yCorr := mdiFlip y θ' b a
            fl := { fl with measured := true }
            ba.Send θ'
      when gA and fl.baDone and not fl.answered:
        fl := { fl with answered := true }
        ab.Send (aliceMsg x θ π pa au θ')
      when gB and fl.abDone and not fl.judged:
        fl := { fl with judged := true }
        vb.Send (bobFinish (ℓ := ℓ) yCorr θ' (aliceMsg x θ π pa au θ')).1

    on out.mm.TakeA =>
      catchup
      (was, w) <- mm.TakeA
      reply out.mm.Taken (was, w)
    on out.mm.TakeB =>
      catchup
      (was, w) <- mm.TakeB
      reply out.mm.Taken (was, w)
    on out.mm.Announce ba =>
      catchup
      mm.Announce ba
      reply out.mm.Done
    on out.mm.Pass =>
      catchup
      mm.Pass
      reply out.mm.Done
    on out.ba.Read =>
      catchup
      said <- ba.Read
      reply out.ba.Message said
    on out.ba.Deliver =>
      catchup
      ba.Deliver
      when fl.measured: fl := { fl with baDone := true }
      reply out.ba.Done
    on out.ab.Read =>
      catchup
      said <- ab.Read
      reply out.ab.Message said
    on out.ab.Deliver =>
      catchup
      ab.Deliver
      when fl.answered and not fl.toBob:
        fl := { fl with abDone := true, toBob := true }
        key.ToBob (bobFinish (ℓ := ℓ) yCorr θ' (aliceMsg x θ π pa au θ')).1
      reply out.ab.Done
    on out.vb.Read =>
      catchup
      said <- vb.Read
      reply out.vb.Message said
    on out.vb.Deliver =>
      catchup
      vb.Deliver
      when fl.judged and not fl.toAlice:
        fl := { fl with toAlice := true }
        key.ToAlice (bobFinish (ℓ := ℓ) yCorr θ' (aliceMsg x θ π pa au θ')).1
      reply out.vb.Done

/-! ## MDI-QKD: the quantum layer, then post-processing -/

protocol mdi_qkd := qlayer_secure on relay ; post_secure

claim mdi_qkd_secure :
  [ relay : MDI_RELAY n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ mdi_qkd ]->  key : KEY_ABORT (Bits ℓ)

/-- **MDI-QKD is secure if its two steps are**: the pipeline's proof, from the proofs of the steps. -/
theorem mdi_qkd_secure_of (hq : qlayer_secure.statement n) (hp : post_secure.statement n m k ℓ t ε) :
    mdi_qkd_secure.statement n m k ℓ t ε :=
  mdi_qkd_secure.proof n m k ℓ t ε hq hp

end ACMDIQKD

end
