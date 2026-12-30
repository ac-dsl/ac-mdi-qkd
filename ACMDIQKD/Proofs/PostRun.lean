/-
# Stage S1a: Unified flat `MDIRunBoth` system and exact real-world simulation

Defines the flat hybrid system `MDIRunBoth mode` (`mode ∈ {real, mid, ideal}`) on `RunState n m k ℓ t`
and quantum register `Qubits n ⊗ Qubits n`, implementing the Lo–Curty–Qi time-reversed entanglement
reduction for MDI-QKD:

* `E.TakeA` / `E.TakeB` prepare `eprN n`, retaining half locally in `Q.1` / `Q.2` and sending the
  other half to Eve.
* `B.Start` (when measuring) applies a basis-independent CPTP map (`prepHonestQ` on the honest
  `Pass` branch, or `prepAdvQ takenA takenB b a` on the adversarial `Announce (b, a)` branch),
  then measures `Q.1` in `θ` (`eprMeasAQ`) and `Q.2` in `θ'` (`eprMeasBQ`) and resets `Q`
  (`eprResetQ`).

Proves exact `0`-error simulation **`obs_real_eq_both`**: the real world (`post` on
`[MDI_MEAS, [AUTH1, [AUTH1_BA, AUTH1_BA]]]`) has the exact same observations as `MDIRunBoth .real`.
-/
import ACMDIQKD.Specs
import ACQuantum.Route
import ACQKD.StdHsys
import ACQKD.SiftSecrecy

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
  ACQKD ACQKD.SiftSecrecy ACMDIQKD
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACMDIQKD.PostRun

noncomputable section

/-! ## Interfaces and relabellings for `post_secure` -/

section Interfaces

variable (n m k ℓ t : ℕ)

/-- The 4 adversarial interfaces of `post`'s assumed resources, as one `QIface`. -/
abbrev EPost : QIface QSys :=
  (MDI_MEAS.E n).sum ((QIface.ofCIface (AUTH1.E (C := QSys) (AliceMsg n m k ℓ t))).sum
    ((QIface.ofCIface (AUTH1_BA.E (C := QSys) (BobMsg n))).sum
      (QIface.ofCIface (AUTH1_BA.E (C := QSys) Bool))))

/-- The 4 honest interfaces of `post`'s assumed resources, as one `QIface`. -/
abbrev HAssump : QIface QSys :=
  (MDI_MEAS.H n).sum ((QIface.ofCIface (AUTH1.H (C := QSys) (AliceMsg n m k ℓ t))).sum
    ((QIface.ofCIface (AUTH1_BA.H (C := QSys) (BobMsg n))).sum
      (QIface.ofCIface (AUTH1_BA.H (C := QSys) Bool))))

/-- The 4 Alice interfaces of `post`'s assumed resources. -/
abbrev AAssump : QIface QSys :=
  (MDI_MEAS.A n).sum ((QIface.ofCIface (AUTH1.A (C := QSys) (AliceMsg n m k ℓ t))).sum
    ((QIface.ofCIface (AUTH1_BA.A (C := QSys) (BobMsg n))).sum
      (QIface.ofCIface (AUTH1_BA.A (C := QSys) Bool))))

/-- The 4 Bob interfaces of `post`'s assumed resources. -/
abbrev BAssump : QIface QSys :=
  (MDI_MEAS.B n).sum ((QIface.ofCIface (AUTH1.B (C := QSys) (AliceMsg n m k ℓ t))).sum
    ((QIface.ofCIface (AUTH1_BA.B (C := QSys) (BobMsg n))).sum
      (QIface.ofCIface (AUTH1_BA.B (C := QSys) Bool))))

/-- The combined outer interface of `post_secure`, as one `QIface`. -/
abbrev PostI : QIface QSys := (KeyH ℓ).sum (EPost n m k ℓ t)

/-- The categorical adversarial interface of `post_secure` (nested `⊕ᵢ`). -/
abbrev EPostIface : AC.Interface QSys :=
  (MDI_MEAS.E n).iface ⊕ᵢ ((AUTH1.E (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTH1_BA.E (C := QSys) (BobMsg n)).iface ⊕ᵢ (AUTH1_BA.E (C := QSys) Bool).iface))

/-- The categorical honest interface of `post`'s assumed resources (nested `⊕ᵢ`). -/
abbrev HAssumpIface : AC.Interface QSys :=
  (MDI_MEAS.H n).iface ⊕ᵢ ((AUTH1.H (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTH1_BA.H (C := QSys) (BobMsg n)).iface ⊕ᵢ (AUTH1_BA.H (C := QSys) Bool).iface))

/-- The categorical Alice interface of `post.alice` (nested `⊕ᵢ`). -/
abbrev AAssumpIface : AC.Interface QSys :=
  (MDI_MEAS.A n).iface ⊕ᵢ ((AUTH1.A (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTH1_BA.A (C := QSys) (BobMsg n)).iface ⊕ᵢ (AUTH1_BA.A (C := QSys) Bool).iface))

/-- The categorical Bob interface of `post.bob` (nested `⊕ᵢ`). -/
abbrev BAssumpIface : AC.Interface QSys :=
  (MDI_MEAS.B n).iface ⊕ᵢ ((AUTH1.B (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTH1_BA.B (C := QSys) (BobMsg n)).iface ⊕ᵢ (AUTH1_BA.B (C := QSys) Bool).iface))

/-- The categorical outer interface of `post_secure`. -/
abbrev PostIface : AC.Interface QSys := (KeyH ℓ).iface ⊕ᵢ EPostIface n m k ℓ t

/-- Flatten `(EPost).iface` to `EPostIface`. -/
def ePostRel : AC.Relabel (EPost n m k ℓ t).iface (EPostIface n m k ℓ t) :=
  sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (AC.Relabel.id _)))

/-- Flatten `(HAssump).iface` to `HAssumpIface`. -/
def hAssumpRel : AC.Relabel (HAssump n m k ℓ t).iface (HAssumpIface n m k ℓ t) :=
  sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (AC.Relabel.id _)))

/-- Flatten `(PostI).iface` to `PostIface`. -/
def postRel : AC.Relabel (PostI n m k ℓ t).iface (PostIface n m k ℓ t) :=
  sumFlatRel (AC.Relabel.id _) (ePostRel n m k ℓ t)

/-- The categorical assumed resource of `post`: `[MDI_MEAS, [AUTH1, [AUTH1_BA, AUTH1_BA]]]`. -/
abbrev assumpRes :=
  (MDI_MEAS n).pair
    ((AUTH1 (C := QSys) (AliceMsg n m k ℓ t)).pair
      ((AUTH1_BA (C := QSys) (BobMsg n)).pair (AUTH1_BA (C := QSys) Bool)))

end Interfaces

/-! ## `RunMode`, `RunState`, and reachability invariant `runInv` -/

/-- Which key `MDIRunBoth` outputs on `A.Get` and `B.Get`. -/
inductive RunMode
  | real
  | mid
  | ideal
  deriving DecidableEq

/-- Plain Lean state of `MDIRunBoth`: classical randomness, outcomes, and control flags. -/
structure RunState (n m k ℓ t : ℕ) where
  x : Bits n
  θ : Bits n
  π : TestSet m k
  pa : Seed m ℓ
  au : Seed m t
  θ' : Bits n
  y : Bits n
  kIdeal : Bits ℓ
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
  deriving DecidableEq

def RunState.equivTuple (n m k ℓ t : ℕ) : RunState n m k ℓ t ≃
    (((Bits n × Bits n) × (TestSet m k × Seed m ℓ)) ×
     ((Seed m t × Bits n) × (Bits n × Bits ℓ))) ×
    ((((Bool × Bool) × (Bool × Bool)) × ((Bool × Option (Bits n × Bits n)) × (Bool × Bool))) ×
     ((Bool × Bool) × (Bool × Bool))) where
  toFun s :=
    ((((s.x, s.θ), (s.π, s.pa)), ((s.au, s.θ'), (s.y, s.kIdeal))),
     ((((s.aliceSent, s.sentB), (s.takenA, s.takenB)),
       ((s.passArmed, s.announced), (s.measured, s.baDelivered))),
      ((s.answered, s.abDelivered), (s.judged, s.vbDelivered))))
  invFun p :=
    { x := p.1.1.1.1, θ := p.1.1.1.2, π := p.1.1.2.1, pa := p.1.1.2.2,
      au := p.1.2.1.1, θ' := p.1.2.1.2, y := p.1.2.2.1, kIdeal := p.1.2.2.2,
      aliceSent := p.2.1.1.1.1, sentB := p.2.1.1.1.2, takenA := p.2.1.1.2.1, takenB := p.2.1.1.2.2,
      passArmed := p.2.1.2.1.1, announced := p.2.1.2.1.2, measured := p.2.1.2.2.1,
      baDelivered := p.2.1.2.2.2, answered := p.2.2.1.1, abDelivered := p.2.2.1.2,
      judged := p.2.2.2.1, vbDelivered := p.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩,
      ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩
    rfl

instance (n m k ℓ t : ℕ) : Fintype (RunState n m k ℓ t) :=
  Fintype.ofEquiv _ (RunState.equivTuple n m k ℓ t).symm

instance (n m k ℓ t : ℕ) : Nonempty (RunState n m k ℓ t) :=
  ⟨(RunState.equivTuple n m k ℓ t).symm
    ((((fun _ => false, fun _ => false), (Classical.ofNonempty, Classical.ofNonempty)),
      ((Classical.ofNonempty, fun _ => false), (fun _ => false, fun _ => false))),
     ((((false, false), (false, false)), ((false, none), (false, false))),
      ((false, false), (false, false))))⟩

instance (n m k ℓ t : ℕ) : CanHold QSys (RunState n m k ℓ t) := inferInstance

section RunOps

variable {n m k ℓ t : ℕ}

def RunState.msg (s : RunState n m k ℓ t) : AliceMsg n m k ℓ t :=
  aliceMsg s.x s.θ s.π s.pa s.au s.θ'

def RunState.finish (s : RunState n m k ℓ t) : Bool × Option (Bits ℓ) :=
  bobFinish (ℓ := ℓ) s.y s.θ' s.msg

def RunState.pass (s : RunState n m k ℓ t) : Bool := s.finish.1

def RunState.aKey (mode : RunMode) (s : RunState n m k ℓ t) : Option (Bits ℓ) :=
  if s.vbDelivered && s.pass then
    match mode with
    | .ideal => some s.kIdeal
    | _ => aliceKey s.x s.θ s.π s.pa s.θ'
  else none

def RunState.bKey (mode : RunMode) (s : RunState n m k ℓ t) : Option (Bits ℓ) :=
  match mode with
  | .real => s.finish.2
  | .mid => if s.pass then aliceKey s.x s.θ s.π s.pa s.θ' else none
  | .ideal => if s.pass then some s.kIdeal else none

/-- Reachability invariant on `RunState`. -/
def runInv (s : RunState n m k ℓ t) : Prop :=
  (s.takenA → s.aliceSent) ∧
  (s.takenB → s.sentB) ∧
  (s.passArmed → s.aliceSent) ∧
  (s.passArmed → s.announced.isNone → !s.takenA) ∧
  (s.measured → s.sentB) ∧
  (s.measured → s.announced.isSome) ∧
  (s.baDelivered → s.measured) ∧
  (s.answered → s.aliceSent ∧ s.baDelivered) ∧
  (s.abDelivered → s.answered) ∧
  (s.judged → s.measured ∧ s.abDelivered) ∧
  (s.vbDelivered → s.judged) ∧
  (s.passArmed → s.announced.isSome → s.measured) ∧
  (s.measured → s.passArmed → s.takenA ∧ s.takenB)

end RunOps

/-! ## Quantum operations for `MDIRunBoth` -/

/-- Replace `Q.1` with half 1 of `eprN n` and output half 2 on `qOut`, leaving `Q.2` untouched. -/
def takeAQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Qubits n ⊗ (Qubits n ⊗ Qubits n) :=
  (λ_ (Qubits n ⊗ Qubits n)).hom ≫
  (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
  (eprN n ▷ Qubits n) ≫
  ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
  (α_ (Qubits n) (Qubits n) (Qubits n)).hom

/-- Replace `Q.2` with half 1 of `eprN n` and output half 2 on `qOut`, leaving `Q.1` untouched. -/
def takeBQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Qubits n ⊗ (Qubits n ⊗ Qubits n) :=
  (λ_ (Qubits n ⊗ Qubits n)).hom ≫
  (Qubits n ◁ (AC.Affine.discard (Qubits n) ≫ eprN n)) ≫
  (α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
  (β_ (Qubits n ⊗ Qubits n) (Qubits n)).hom

/-- Output `vacuum n` on `qOut`, leaving `Q` untouched. -/
def takeNothingQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Qubits n ⊗ (Qubits n ⊗ Qubits n) :=
  vacuum n ▷ (Qubits n ⊗ Qubits n)

/-- Honest `B.Start` quantum preparation: discard `Q` and prepare `eprN n`. -/
def prepHonestQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  𝟙_ QSys ◁ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ eprN n)

/-- Adversarial `B.Start` quantum preparation: replace untaken halves with `maxMixedN n` and apply
`pauliN b a` to `Q.2` if `takenB`. Basis-independent CPTP map. -/
def prepAdvQ (n : ℕ) (takenA takenB : Bool) (b a : Bits n) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  𝟙_ QSys ◁
    ((if takenA then 𝟙 (Qubits n) else AC.Affine.discard (Qubits n) ≫ maxMixedN n) ⊗ₘ
     (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n))

/-! ## `MDIRunBoth` hybrid system -/

/-- Initial program of `MDIRunBoth`. -/
def runInit (n m k ℓ t : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n ⊗ Qubits n) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
  .map ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) <|
    .pure
      { x := zeroBits n, θ, π, pa, au, θ', y := zeroBits n, kIdeal,
        aliceSent := false, sentB := false, takenA := false, takenB := false,
        passArmed := false, announced := none, measured := false,
        baDelivered := false, answered := false, abDelivered := false,
        judged := false, vbDelivered := false }

/-- Step handler of `MDIRunBoth`: measures both halves at `B.Start`; `A.Get` is classical. -/
def runBothHandle (mode : RunMode) (n m k ℓ t : ℕ) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), _, s =>
      .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        .pure (s.aKey mode, { s with answered := true })
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if !s.measured then
        if s.passArmed && s.announced.isNone && (!s.sentB || !s.takenB) then
          .draw (Bits n × Bits n) inferInstance inferInstance inferInstance fun ba =>
          .map (prepHonestQ n) <|
          .meas (Bits n) inferInstance (eprMeasAQ s.θ) fun x' =>
          .meas (Bits n) inferInstance (eprMeasBQ s.θ') fun y' =>
          .map (eprResetQ n) <|
            .pure ((), { s with
              x := x', y := y', sentB := true, takenA := true, takenB := true,
              announced := some ba, measured := true })
        else
          match s.announced with
          | some (b, a) =>
              .map (prepAdvQ n s.takenA s.takenB b a) <|
              .meas (Bits n) inferInstance (eprMeasAQ s.θ) fun x' =>
              .meas (Bits n) inferInstance (eprMeasBQ s.θ') fun y' =>
              .map (eprResetQ n) <|
                .pure ((), { s with x := x', y := y', sentB := true, measured := true })
          | none =>
              .pure ((), { s with sentB := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered then
        .pure (s.bKey mode, { s with judged := true })
      else
        .pure (none, s)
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
      else
        .pure ((), s)
  | .inr (.inl .Pass), _, s =>
      if s.aliceSent && !s.takenA && !s.passArmed && s.announced.isNone then
        .pure ((), { s with passArmed := true })
      else
        .pure ((), s)
  | .inr (.inr (.inl .Read)), _, s =>
      .pure (if s.answered then some s.msg else none, s)
  | .inr (.inr (.inl .Deliver)), _, s =>
      .pure ((), { s with abDelivered := s.abDelivered || s.answered })
  | .inr (.inr (.inr (.inl .Read))), _, s =>
      .pure (if s.measured then some s.θ' else none, s)
  | .inr (.inr (.inr (.inl .Deliver))), _, s =>
      .pure ((), { s with baDelivered := s.baDelivered || s.measured })
  | .inr (.inr (.inr (.inr .Read))), _, s =>
      .pure (if s.judged then some s.pass else none, s)
  | .inr (.inr (.inr (.inr .Deliver))), _, s =>
      .pure ((), { s with vbDelivered := s.vbDelivered || s.judged })

/-- Flat `HSystem` for MDI-QKD measuring both halves at `B.Start`. -/
abbrev MDIRunBoth (mode : RunMode) (n m k ℓ t : ℕ) :
    HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := runInit n m k ℓ t
  handle := runBothHandle mode n m k ℓ t

/-! ## Reusable quantum simulation helpers (`measOrSample` and the 4 MDI-QKD identities) -/

/-- Measure a single `Qubits n` register in basis `θ` if `taken = true`, or discard and sample
uniformly if `taken = false`, then feed the resulting bitstring into `k`. -/
def measOrSample1 {n : ℕ} {D : QSys} (taken : Bool) (θ : Bits n)
    (k : Bits n → (𝟙_ QSys ⟶ D)) : Qubits n ⟶ D :=
  if taken then
    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
      (measBB84 θ ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
      (fun x => (λ_ (𝟙_ QSys)).hom ≫ k x)
  else
    AC.Affine.discard (Qubits n) ≫ ACLang.sample (C := QSys) (Bits n) k

/-- Measure or sample both halves of `Qubits n ⊗ Qubits n` into `k x y`. -/
def measOrSample2 {n : ℕ} {D : QSys} (takenA takenB : Bool) (θ θ' : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) : Qubits n ⊗ Qubits n ⟶ D :=
  if takenA then
    AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
      ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
      (fun x => (λ_ (Qubits n)).hom ≫ measOrSample1 takenB θ' (k x))
  else
    (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫
      ACLang.sample (C := QSys) (Bits n) (fun x => measOrSample1 takenB θ' (k x))

/-- `measOrSample1 false θ` commutes with `maxMixedN n ≫ measBB84 θ`. -/
theorem maxMixedN_measOrSample1 {n : ℕ} {D : QSys} (θ : Bits n) (k : Bits n → (𝟙_ QSys ⟶ D)) :
    (AC.Affine.discard (Qubits n) ≫ maxMixedN n) ≫ measOrSample1 true θ k =
    measOrSample1 false θ k := by
  simp only [measOrSample1, ↓reduceIte, Bool.false_eq_true, Category.assoc]
  rw [maxMixedN_measBB84_case]

/-- Applying `pauliN b a` then measuring in `θ'` flips the outcome by `mdiFlip · θ' b a`. -/
theorem pauliN_measOrSample1 {n : ℕ} {D : QSys} (b a θ' : Bits n) (k : Bits n → (𝟙_ QSys ⟶ D)) :
    pauliN b a ≫ measOrSample1 true θ' k =
    measOrSample1 true θ' (fun y => k (mdiFlip y θ' b a)) := by
  simp only [measOrSample1, ↓reduceIte, AC.Register.comp_case]
  have h1 : pauliN b a ≫ measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv) =
      ((λ_ (Qubits n)).inv ≫ (𝟙_ QSys ◁ (ρ_ (Qubits n)).inv)) ≫
        (𝟙_ QSys ◁ ((pauliN b a ≫ measBB84 θ') ▷ 𝟙_ QSys)) := by qroute
  have h2 : measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv) =
      ((λ_ (Qubits n)).inv ≫ (𝟙_ QSys ◁ (ρ_ (Qubits n)).inv)) ≫
        (𝟙_ QSys ◁ (measBB84 θ' ▷ 𝟙_ QSys)) := by qroute
  rw [h1, h2, ← AC.Register.comp_case, ← AC.Register.comp_case, pauliN_measBB84_case]

/-- Decompose a product basis matrix `single (a₁, b₁) (a₂, b₂) 1` as a Kronecker product. -/
private theorem single_pair {A B : QSys} (a₁ a₂ : A.carrier) (b₁ b₂ : B.carrier) :
    let _ := A.decEq; let _ := B.decEq
    (Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ) : Matrix (A ⊗ B : QSys) _ ℂ) =
    qkron (Matrix.single a₁ a₂ 1) (Matrix.single b₁ b₂ 1) := by
  let _ := A.decEq; let _ := B.decEq
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [qkron, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases h1 : a₁ = u₁
  · subst h1
    by_cases h2 : a₂ = u₂
    · subst h2
      by_cases h3 : b₁ = v₁
      · subst h3
        by_cases h4 : b₂ = v₂
        · subst h4; simp
        · simp [h4]
      · simp [h3]; rintro ⟨⟩; exact (h3 rfl).elim
    · simp [h2]
  · simp [h1]; rintro ⟨⟩; exact (h1 rfl).elim

/-- Entry of `QSys.mm (eprN n) unitMat`, typed over `(Qubits n).carrier` so `simp`/`rw`
never trips on `implicit` transparency of `(Qubits n ⊗ Qubits n).carrier`. -/
private def eprEntry (n : ℕ) (u₁ v₁ u₂ v₂ : (Qubits n).carrier) : ℂ :=
  QSys.mm (eprN n) unitMat (u₁, v₁) (u₂, v₂)

/-- Diagonal entry of `QSys.mm (measBB84 θ) (Matrix.single u₁ u₂ 1)` at outcome `x`. -/
private def measDiag {n : ℕ} (θ : Bits n) (u₁ u₂ : (Qubits n).carrier) (x : Bits n) : ℂ :=
  let _ := (Qubits n).decEq
  QSys.mm (measBB84 θ) (Matrix.single u₁ u₂ 1) x x

/-- Expand `QSys.mm (eprN n) unitMat` in the product computational basis. -/
private theorem epr_decomp (n : ℕ) :
    QSys.mm (eprN n) unitMat =
    ∑ u₁ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
      ∑ u₂ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
        ∑ v₁ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
          ∑ v₂ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
            eprEntry n u₁ v₁ u₂ v₂ •
              qkron (@Matrix.single (Qubits n).carrier (Qubits n).carrier ℂ (Qubits n).decEq (Qubits n).decEq _ u₁ u₂ 1)
                (@Matrix.single (Qubits n).carrier (Qubits n).carrier ℂ (Qubits n).decEq (Qubits n).decEq _ v₁ v₂ 1) := by
  let _ := (Qubits n).fintype; let _ := (Qubits n).decEq
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  simp only [eprEntry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, qkron,
    Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p₁ (fun z _ hz => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single p₂ (fun z _ hz => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single q₁ (fun z _ hz => Finset.sum_eq_zero fun _ _ => by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single q₂ (fun z _ hz => by simp [hz]) (by simp)]
  simp [unitMat]

private theorem select_qkron_unit {n : ℕ}
    (M : Matrix (AC.reg QSys (Bits n)) (AC.reg QSys (Bits n)) ℂ) (y : Bits n) :
    QSys.mm (λ_ (𝟙_ QSys)).hom
      (QSys.select (L := 𝟙_ QSys) (R := 𝟙_ QSys) y
        (qkron (X := 𝟙_ QSys) (Y := AC.reg QSys (Bits n) ⊗ 𝟙_ QSys) unitMat
          (qkron (X := AC.reg QSys (Bits n)) (Y := 𝟙_ QSys) M unitMat))) =
    M y y • unitMat := by
  ext ⟨⟩ ⟨⟩
  simp [QSys.mm_leftUnitor_hom, QSys.select, MatrixMap.submatrix, qkron, unitMat]

private theorem select_qkron_left {n : ℕ}
    (M : Matrix (AC.reg QSys (Bits n)) (AC.reg QSys (Bits n)) ℂ)
    (N : Matrix (Qubits n) (Qubits n) ℂ) (x : Bits n) :
    QSys.mm (λ_ (Qubits n)).hom
      (QSys.select (L := 𝟙_ QSys) (R := Qubits n) x
        (qkron (X := 𝟙_ QSys) (Y := AC.reg QSys (Bits n) ⊗ Qubits n) unitMat
          (qkron (X := AC.reg QSys (Bits n)) (Y := Qubits n) M N))) =
    M x x • N := by
  ext w₁ w₂
  simp [QSys.mm_leftUnitor_hom, QSys.select, MatrixMap.submatrix, qkron, unitMat]

/-- Commuting two `AC.Register.case` measurements on disjoint tensor factors `A` and `B`. -/
private theorem case_comm_LR {A A' B B' D : QSys} {X Y : Type}
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : A ⟶ AC.reg QSys X ⊗ A') (g : B ⟶ AC.reg QSys Y ⊗ B')
    (k : X → Y → (A' ⊗ B' ⟶ D)) :
    AC.Register.case (L := A) (R := B') (A ◁ g)
      (fun y => AC.Register.case (L := 𝟙_ QSys) (R := A' ⊗ B')
        ((f ▷ B') ≫ (α_ (AC.reg QSys X) A' B').hom ≫ (λ_ _).inv) (fun x => (λ_ (A' ⊗ B')).hom ≫ k x y)) =
    AC.Register.case (L := 𝟙_ QSys) (R := A' ⊗ B)
      ((f ▷ B) ≫ (α_ (AC.reg QSys X) A' B).hom ≫ (λ_ _).inv)
      (fun x => (λ_ (A' ⊗ B)).hom ≫
        AC.Register.case (L := A') (R := B') (A' ◁ g) (fun y => k x y)) := by
  let _ := A.fintype; let _ := A.decEq; let _ := B.fintype; let _ := B.decEq
  let _ := A'.fintype; let _ := A'.decEq; let _ := B'.fintype; let _ := B'.decEq
  let _ := D.fintype; let _ := D.decEq
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
  rw [single_pair]
  simp only [QSys.register_case, QSys.mm_case, QSys.caseMap, LinearMap.sum_apply, LinearMap.comp_apply,
    QSys.mm_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [qroute_simps]
  have hwL : ∀ {X₁ Y₁ X₂ : QSys} (φ : X₁ ⟶ Y₁) (M₁ : Matrix X₁ X₁ ℂ) (M₂ : Matrix X₂ X₂ ℂ),
      QSys.mm (X₂ ◁ φ) (qkron M₂ M₁) = qkron M₂ (QSys.mm φ M₁) := by
    intro X₁ Y₁ X₂ φ M₁ M₂; simp only [qroute_simps]
  have hwR : ∀ {X₁ Y₁ X₂ : QSys} (φ : X₁ ⟶ Y₁) (M₁ : Matrix X₁ X₁ ℂ) (M₂ : Matrix X₂ X₂ ℂ),
      QSys.mm (φ ▷ X₂) (qkron M₁ M₂) = qkron (QSys.mm φ M₁) M₂ := by
    intro X₁ Y₁ X₂ φ M₁ M₂; simp only [qroute_simps]
  rw [hwL g]
  have hselR : QSys.select (L := A) (R := B') y (qkron (Matrix.single a₁ a₂ (1 : ℂ)) (QSys.mm g (Matrix.single b₁ b₂ 1))) =
      qkron (Matrix.single a₁ a₂ 1)
        ((QSys.mm g (Matrix.single b₁ b₂ 1)).submatrix (fun q => (y, q)) (fun q => (y, q))) := by
    ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩; rfl
  have hselL :
      QSys.mm (λ_ (A' ⊗ B)).hom
        (QSys.select (L := 𝟙_ QSys) (R := A' ⊗ B) x
          (qkron unitMat
            (QSys.mm (α_ (AC.reg QSys X) A' B).hom
              (qkron (QSys.mm f (Matrix.single a₁ a₂ 1)) (Matrix.single b₁ b₂ (1 : ℂ)))))) =
      qkron ((QSys.mm f (Matrix.single a₁ a₂ 1)).submatrix (fun p => (x, p)) (fun p => (x, p)))
        (Matrix.single b₁ b₂ 1) := by
    ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp [QSys.select, MatrixMap.submatrix, QSys.mm_leftUnitor_hom, QSys.mm_associator_hom,
      qkron, unitMat]
  rw [hselR, hwR f, hselL, hwL g]
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  simp [QSys.select, MatrixMap.submatrix, QSys.mm_leftUnitor_hom, QSys.mm_associator_hom,
    qkron, unitMat]

/-- Honest MDI-QKD entanglement-swapping + Pauli-correction identity:
drawing `ba` uniformly, preparing `eprN n`, measuring in `(θ, θ')`, and feeding `(x, yCorr, ba)`
to `k` is identical to drawing `(x, y)` uniformly, preparing `prepBB84 x θ` and `prepBB84 y θ'`,
measuring in the Bell basis `bellMeasN n` → `ba`, and feeding `(x, mdiFlip y θ' ba.1 ba.2, ba)`. -/
theorem honest_mdi_bell_equiv {n : ℕ} {D : QSys} (θ θ' : Bits n)
    (k : Bits n → Bits n → (Bits n × Bits n) → (𝟙_ QSys ⟶ D)) :
    ACLang.sample (C := QSys) (Bits n × Bits n) (fun ba =>
      eprN n ≫
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
          (fun x => (λ_ (Qubits n)).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
              (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x y ba))) =
    ACLang.sample (C := QSys) (Bits n) (fun x =>
      ACLang.sample (C := QSys) (Bits n) (fun y =>
        ((λ_ (𝟙_ QSys)).inv ≫ (prepBB84 x θ ⊗ₘ prepBB84 y θ')) ≫
          AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
            (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) := by
  have hlhs :
      ACLang.sample (C := QSys) (Bits n × Bits n) (fun ba =>
        eprN n ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (fun x => (λ_ (Qubits n)).hom ≫
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x y ba))) =
      ACLang.sample (C := QSys) (Bits n × Bits n) (fun ba =>
        eprN n ≫ (Qubits n ◁ pauliN ba.1 ba.2) ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (fun x => (λ_ (Qubits n)).hom ≫
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) := by
    refine congrArg (ACLang.sample (C := QSys) (Bits n × Bits n)) (funext fun ⟨b, a⟩ => ?_)
    congr 1
    symm
    rw [AC.Register.comp_case]
    symm
    refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := pauliN b a) (by qroute) fun x => ?_
    rw [← Category.assoc]
    have hlu : (𝟙 (𝟙_ QSys) ⊗ₘ pauliN b a) ≫ (λ_ (Qubits n)).hom = (λ_ (Qubits n)).hom ≫ pauliN b a := by
      qroute
    rw [hlu, Category.assoc]
    congr 1
    have hp := pauliN_measOrSample1 b a θ' (fun y => k x (mdiFlip y θ' b a) (b, a))
    simp only [measOrSample1, ↓reduceIte, mdiFlip_mdiFlip] at hp
    exact hp
  rw [hlhs, ← eprN_eprN_bellMeasN_case]
  have hrhs1 : ∀ (x : Bits n),
      ACLang.sample (C := QSys) (Bits n) (fun y =>
        ((λ_ (𝟙_ QSys)).inv ≫ (prepBB84 x θ ⊗ₘ prepBB84 y θ')) ≫
          AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
            (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) =
      eprN n ≫
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ' ▷ Qubits n) ≫ (λ_ _).inv)
          (fun y => (λ_ (Qubits n)).hom ≫
            ((λ_ (Qubits n)).inv ≫ (prepBB84 x θ ▷ Qubits n)) ≫
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) := by
    intro x
    rw [eprN_meas_case θ']
    refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun y => ?_)
    have hpre : (λ_ (𝟙_ QSys)).inv ≫ (prepBB84 x θ ⊗ₘ prepBB84 y θ') =
        prepBB84 y θ' ≫ ((λ_ (Qubits n)).inv ≫ (prepBB84 x θ ▷ Qubits n)) := by qroute
    rw [hpre, Category.assoc]
  simp_rw [hrhs1]
  have hrhs2 :
      ACLang.sample (C := QSys) (Bits n) (fun x =>
        eprN n ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((measBB84 θ' ▷ Qubits n) ≫ (λ_ _).inv)
            (fun y => (λ_ (Qubits n)).hom ≫
              ((λ_ (Qubits n)).inv ≫ (prepBB84 x θ ▷ Qubits n)) ≫
                AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                  (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                  (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) =
      ((λ_ (𝟙_ QSys)).inv ≫ (eprN n ⊗ₘ eprN n)) ≫
        swapMid n ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ (Qubits n ⊗ Qubits n))
            (((measBB84 θ ▷ Qubits n) ▷ (Qubits n ⊗ Qubits n)) ≫
              (α_ (AC.reg QSys (Bits n)) (Qubits n) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
            (fun x => (λ_ _).hom ≫
              AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ Qubits n)
                ((measBB84 θ' ▷ (Qubits n ⊗ Qubits n)) ≫ (λ_ _).inv)
                (fun y => (λ_ _).hom ≫
                  AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                    (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                    (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) := by
    symm
    have hpre : ((λ_ (𝟙_ QSys)).inv ≫ (eprN n ⊗ₘ eprN n)) ≫ swapMid n =
        eprN n ≫ (ρ_ (Qubits n ⊗ Qubits n)).inv ≫ ((Qubits n ⊗ Qubits n) ◁ eprN n) ≫ swapMid n := by
      qroute
    rw [← Category.assoc, hpre, Category.assoc, Category.assoc, AC.Register.comp_case]
    have hcase1 :
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ (Qubits n ⊗ Qubits n))
          (((ρ_ (Qubits n ⊗ Qubits n)).inv ≫ ((Qubits n ⊗ Qubits n) ◁ eprN n) ≫ swapMid n) ≫
            (((measBB84 θ ▷ Qubits n) ▷ (Qubits n ⊗ Qubits n)) ≫
              (α_ (AC.reg QSys (Bits n)) (Qubits n) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv))
          (fun x => (λ_ _).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ Qubits n)
              ((measBB84 θ' ▷ (Qubits n ⊗ Qubits n)) ≫ (λ_ _).inv)
              (fun y => (λ_ _).hom ≫
                AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                  (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                  (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) =
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
          (fun x => (λ_ (Qubits n)).hom ≫
            ((ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n) ≫
              (α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
              ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
              (α_ (Qubits n) (Qubits n) (Qubits n)).hom) ≫
            AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ Qubits n)
              ((measBB84 θ' ▷ (Qubits n ⊗ Qubits n)) ≫ (λ_ _).inv)
              (fun y => (λ_ _).hom ≫
                AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                  (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                  (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) := by
      symm
      refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys))
        (q := (ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n) ≫
          (α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
          ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
          (α_ (Qubits n) (Qubits n) (Qubits n)).hom)
        (by
          -- Naturality: `((α_ ...).inv ≫ ((measBB84 θ ▷ Qubits n) ▷ _) ≫ (α_ ...).hom) = measBB84 θ ▷ _`
          have hnat : ((α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).inv ≫
              ((measBB84 θ ▷ Qubits n) ▷ (Qubits n ⊗ Qubits n))) ≫
              (α_ (AC.reg QSys (Bits n)) (Qubits n) (Qubits n ⊗ Qubits n)).hom =
              measBB84 θ ▷ (Qubits n ⊗ (Qubits n ⊗ Qubits n)) := by qroute
          dsimp only [swapMid]
          simp only [Category.assoc]
          rw [← Category.assoc ((α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).inv),
            ← Category.assoc ((α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).inv ≫ _), hnat]
          have hswap :
              ((ρ_ (Qubits n ⊗ Qubits n)).inv ≫ ((Qubits n ⊗ Qubits n) ◁ eprN n) ≫
                (α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).hom ≫
                (Qubits n ◁ ((α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
                  ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
                  (α_ (Qubits n) (Qubits n) (Qubits n)).hom))) ≫
                (measBB84 θ ▷ (Qubits n ⊗ (Qubits n ⊗ Qubits n))) ≫ (λ_ _).inv =
              ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv) ≫
                (𝟙 (𝟙_ QSys) ⊗ₘ (AC.reg QSys (Bits n) ◁
                  ((ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n) ≫
                    (α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
                    ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
                    (α_ (Qubits n) (Qubits n) (Qubits n)).hom))) := by
            have h1 : ((ρ_ (Qubits n ⊗ Qubits n)).inv ≫ ((Qubits n ⊗ Qubits n) ◁ eprN n)) ≫
                (α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).hom =
                Qubits n ◁ ((ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n)) := by
              apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
              refine mm_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
              rw [single_pair]; simp only [QSys.mm_comp, LinearMap.comp_apply, qroute_simps]
            rw [← Category.assoc ((ρ_ _).inv), ← Category.assoc ((ρ_ _).inv ≫ _), h1]
            simp only [Category.assoc, ← whiskerLeft_comp]
            rw [← Category.assoc (Qubits n ◁ _), whisker_exchange]
            simp only [Category.assoc]
            congr 1
            rw [CategoryTheory.MonoidalCategory.tensorHom_def (C := QSys),
              CategoryTheory.MonoidalCategory.id_whiskerRight (C := QSys), Category.id_comp]
            exact CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality (C := QSys) _
          simpa only [Category.assoc] using hswap) fun x => ?_
      simp only [← Category.assoc]; congr 1; qroute
    rw [AC.Register.comp_case, ← Category.assoc, hcase1, eprN_meas_case θ]
    refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x => ?_)
    have hpull2 :
        prepBB84 x θ ≫
          ((ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n) ≫
            (α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
            ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
            (α_ (Qubits n) (Qubits n) (Qubits n)).hom) =
        eprN n ≫
          (Qubits n ◁ ((λ_ (Qubits n)).inv ≫ (prepBB84 x θ ▷ Qubits n))) := by
      apply QSys.hom_ext
      change QSys.mm _ = QSys.mm _
      refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
      have hepr : QSys.mm (eprN n) (Matrix.single PUnit.unit PUnit.unit 1) =
          ∑ u₁ : Bits n, ∑ u₂ : Bits n, ∑ v₁ : Bits n, ∑ v₂ : Bits n,
            QSys.mm (eprN n) unitMat (u₁, v₁) (u₂, v₂) •
              qkron (Matrix.single u₁ u₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
                (Matrix.single v₁ v₂ (1 : ℂ)) := by
        ext ⟨(p₁ : Bits n), (q₁ : Bits n)⟩ ⟨(p₂ : Bits n), (q₂ : Bits n)⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, qkron,
          Matrix.kroneckerMap_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single p₁ (fun z _ hz => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz]) (by simp)]
        rw [Finset.sum_eq_single p₂ (fun z _ hz => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz]) (by simp)]
        rw [Finset.sum_eq_single q₁ (fun z _ hz => Finset.sum_eq_zero fun _ _ => by simp [hz]) (by simp)]
        rw [Finset.sum_eq_single q₂ (fun z _ hz => by simp [hz]) (by simp)]
        simp [unitMat]
      have hL : QSys.mm ((ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n))
          (QSys.mm (prepBB84 x θ) (Matrix.single PUnit.unit PUnit.unit 1)) =
          ∑ u₁ : Bits n, ∑ u₂ : Bits n, ∑ v₁ : Bits n, ∑ v₂ : Bits n,
            QSys.mm (eprN n) unitMat (u₁, v₁) (u₂, v₂) •
              qkron (QSys.mm (prepBB84 x θ) unitMat)
                (qkron (Matrix.single u₁ u₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
                  (Matrix.single v₁ v₂ (1 : ℂ))) := by
        have h1 : QSys.mm (ρ_ (Qubits n)).inv (QSys.mm (prepBB84 x θ) (Matrix.single PUnit.unit PUnit.unit 1)) =
            qkron (QSys.mm (prepBB84 x θ) unitMat) (Matrix.single PUnit.unit PUnit.unit 1) := by
          ext ⟨p₁, ⟨⟩⟩ ⟨p₂, ⟨⟩⟩; simp [QSys.mm_rightUnitor_inv, MatrixMap.submatrix, qkron, unitMat]
        rw [QSys.mm_comp, LinearMap.comp_apply, h1]
        simp only [qroute_simps]
        conv_lhs =>
          rw [show QSys.mm (eprN n) unitMat =
            ∑ u₁ : Bits n, ∑ u₂ : Bits n, ∑ v₁ : Bits n, ∑ v₂ : Bits n,
              QSys.mm (eprN n) unitMat (u₁, v₁) (u₂, v₂) •
                qkron (Matrix.single u₁ u₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
                  (Matrix.single v₁ v₂ (1 : ℂ)) from hepr]
        ext ⟨p₁, q₁, r₁⟩ ⟨p₂, q₂, r₂⟩
        simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ =>
          Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
        ring
      simp only [QSys.mm_comp, LinearMap.comp_apply]
      rw [show QSys.mm (Qubits n ◁ eprN n) (QSys.mm (ρ_ (Qubits n)).inv (QSys.mm (prepBB84 x θ) (Matrix.single PUnit.unit PUnit.unit 1))) =
          QSys.mm ((ρ_ (Qubits n)).inv ≫ (Qubits n ◁ eprN n)) (QSys.mm (prepBB84 x θ) (Matrix.single PUnit.unit PUnit.unit 1)) from rfl]
      rw [hL, hepr]
      simp only [map_sum, map_smul, qroute_simps]
    rw [← Category.assoc, hpull2, Category.assoc]
    congr 1
    rw [AC.Register.comp_case]
    symm
    refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys))
      (q := (λ_ (Qubits n)).inv ≫ (prepBB84 x θ ▷ Qubits n))
      (by
        rw [← Category.assoc (Qubits n ◁ _), whisker_exchange]
        simp only [Category.assoc]
        congr 1
        rw [CategoryTheory.MonoidalCategory.tensorHom_def (C := QSys),
          CategoryTheory.MonoidalCategory.id_whiskerRight (C := QSys), Category.id_comp]
        exact CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality (C := QSys) _) fun y => ?_
    simp only [← Category.assoc]
    congr 1; qroute
  rw [hrhs2]
  rw [show AC.Register.case (L := Qubits n ⊗ Qubits n) (R := 𝟙_ QSys)
      (swapMid n ≫ ((Qubits n ⊗ Qubits n) ◁ bellMeasN n) ≫ ((Qubits n ⊗ Qubits n) ◁ (ρ_ _).inv))
      (fun ba => (ρ_ (Qubits n ⊗ Qubits n)).hom ≫
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
          (fun x => (λ_ (Qubits n)).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
              (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) =
      swapMid n ≫ AC.Register.case (L := Qubits n ⊗ Qubits n) (R := 𝟙_ QSys)
        (((Qubits n ⊗ Qubits n) ◁ bellMeasN n) ≫ ((Qubits n ⊗ Qubits n) ◁ (ρ_ _).inv))
        (fun ba => (ρ_ (Qubits n ⊗ Qubits n)).hom ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (fun x => (λ_ (Qubits n)).hom ≫
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) from
    (AC.Register.comp_case _ _ _).symm]
  congr 1; congr 1
  -- Commute `bellMeasN n` (on right) past `measBB84 θ` and `measBB84 θ'` (on left) via `case_comm_LR`!
  have hc1 := case_comm_LR
    (A := Qubits n ⊗ Qubits n) (A' := Qubits n) (B := Qubits n ⊗ Qubits n) (B' := 𝟙_ QSys)
    (measBB84 θ ▷ Qubits n) (bellMeasN n ≫ (ρ_ _).inv)
    (fun x ba => (ρ_ (Qubits n)).hom ≫
      AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
        (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
        (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))
  have hc2 : ∀ x,
      AC.Register.case (L := Qubits n) (R := 𝟙_ QSys) (Qubits n ◁ (bellMeasN n ≫ (ρ_ _).inv))
        (fun ba => (ρ_ (Qubits n)).hom ≫
          AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
            (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) =
      AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ Qubits n)
        ((measBB84 θ' ▷ (Qubits n ⊗ Qubits n)) ≫ (λ_ _).inv)
        (fun y => (λ_ _).hom ≫
          AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
            (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) := fun x => by
    have h := case_comm_LR
      (A := Qubits n) (A' := 𝟙_ QSys) (B := Qubits n ⊗ Qubits n) (B' := 𝟙_ QSys)
      (measBB84 θ' ≫ (ρ_ _).inv) (bellMeasN n ≫ (ρ_ _).inv)
      (fun y ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)
    have hL :
        AC.Register.case (L := Qubits n) (R := 𝟙_ QSys) (Qubits n ◁ (bellMeasN n ≫ (ρ_ _).inv))
          (fun ba => (ρ_ (Qubits n)).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
              (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) =
        AC.Register.case (L := Qubits n) (R := 𝟙_ QSys) (Qubits n ◁ (bellMeasN n ≫ (ρ_ _).inv))
          (fun ba => AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ 𝟙_ QSys)
            (((measBB84 θ' ≫ (ρ_ _).inv) ▷ 𝟙_ QSys) ≫ (α_ _ _ _).hom ≫ (λ_ _).inv)
            (fun y => (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) := by
      congr 1; funext ba
      rw [AC.Register.comp_case]
      symm
      refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := (λ_ (𝟙_ QSys)).hom) (by qroute) fun y => ?_
      simp only [← Category.assoc]; congr 1; qroute
    have hR :
        AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
          (((measBB84 θ' ≫ (ρ_ _).inv) ▷ (Qubits n ⊗ Qubits n)) ≫ (α_ _ _ _).hom ≫ (λ_ _).inv)
          (fun y => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              (𝟙_ QSys ◁ (bellMeasN n ≫ (ρ_ _).inv))
              (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) =
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ Qubits n)
          ((measBB84 θ' ▷ (Qubits n ⊗ Qubits n)) ≫ (λ_ _).inv)
          (fun y => (λ_ _).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              (bellMeasN n ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
              (fun ba => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba)) := by
      symm
      refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := (λ_ (Qubits n ⊗ Qubits n)).inv) (by qroute) fun y => ?_
      rw [← Category.assoc]
      have hl : (𝟙 (𝟙_ QSys) ⊗ₘ (λ_ (Qubits n ⊗ Qubits n)).inv) ≫ (λ_ _).hom =
          (λ_ _).hom ≫ (λ_ (Qubits n ⊗ Qubits n)).inv := by qroute
      rw [hl, Category.assoc]
      congr 1
      rw [AC.Register.comp_case]
      symm
      refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (𝟙_ QSys)) (by qroute) fun ba => ?_
      rw [← Category.assoc]; congr 1; qroute
    exact hL.trans (h.trans hR)
  have hLHS :
      AC.Register.case (L := Qubits n ⊗ Qubits n) (R := 𝟙_ QSys)
        (((Qubits n ⊗ Qubits n) ◁ bellMeasN n) ≫ ((Qubits n ⊗ Qubits n) ◁ (ρ_ _).inv))
        (fun ba => (ρ_ (Qubits n ⊗ Qubits n)).hom ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (fun x => (λ_ (Qubits n)).hom ≫
              AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) =
      AC.Register.case (L := Qubits n ⊗ Qubits n) (R := 𝟙_ QSys)
        ((Qubits n ⊗ Qubits n) ◁ (bellMeasN n ≫ (ρ_ _).inv))
        (fun ba => AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ 𝟙_ QSys)
          (((measBB84 θ ▷ Qubits n) ▷ 𝟙_ QSys) ≫ (α_ _ _ _).hom ≫ (λ_ _).inv)
          (fun x => (λ_ (Qubits n ⊗ 𝟙_ QSys)).hom ≫ (ρ_ (Qubits n)).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
              (fun y => (λ_ (𝟙_ QSys)).hom ≫ k x (mdiFlip y θ' ba.1 ba.2) ba))) := by
    rw [← whiskerLeft_comp]
    congr 1; funext ba
    rw [AC.Register.comp_case]
    symm
    refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := (ρ_ (Qubits n)).hom) (by qroute) fun x => ?_
    simp only [← Category.assoc]; congr 1; qroute
  rw [hLHS, hc1]
  refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (Qubits n ⊗ (Qubits n ⊗ Qubits n))) (by qroute) fun x => ?_
  rw [← Category.assoc]
  have hl : (𝟙 (𝟙_ QSys) ⊗ₘ 𝟙 (Qubits n ⊗ (Qubits n ⊗ Qubits n))) ≫ (λ_ _).hom = (λ_ _).hom := by qroute
  rw [hl, hc2 x]

/-! ## Additional quantum simulation lemmas for `TakeA`, `TakeB`, and adversarial `B.Start` -/

/-- Reindexing `ACLang.sample` by an equivalence `e : X ≃ X`. -/
theorem sample_reindex {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {D : QSys}
    (e : X ≃ X) (k : X → (𝟙_ QSys ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => k (e x)) = ACLang.sample (C := QSys) X k := by
  let _ := D.fintype; let _ := D.decEq
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
  simp only [QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  exact Fintype.sum_equiv e (fun x => invCard X • QSys.mm (k (e x)) _)
    (fun x => invCard X • QSys.mm (k x) _) (fun _ => rfl)

/-- Per-outcome matrix identity for `eprN_meas_case`: selecting `x` from `(measBB84 θ ▷ Qubits n)`
on `eprN n` gives `invCard (Bits n) • QSys.mm (prepBB84 x θ) unitMat`. -/
theorem eprN_meas_select {n : ℕ} (θ : Bits n) (x : Bits n) :
    QSys.mm (λ_ (Qubits n)).hom
      (QSys.select (L := 𝟙_ QSys) (R := Qubits n) x
        (QSys.mm ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
          (QSys.mm (eprN n) unitMat))) =
    invCard (Bits n) • QSys.mm (prepBB84 x θ) unitMat := by
  have h := congrArg (fun f => QSys.mm f unitMat)
    (eprN_meas_case (n := n) θ (D := AC.reg QSys (Bits n) ⊗ Qubits n)
      (fun z => (λ_ (Qubits n)).inv ≫ (AC.Register.point z ▷ Qubits n)))
  ext (u : Bits n) (v : Bits n)
  have hEntry := congrArg (fun M => M (x, u) (x, v)) h
  simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
    QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at hEntry
  -- Extract the `z = x` term on both sides!
  have hpoint : ∀ (z : Bits n) (N : Matrix (Qubits n) (Qubits n) ℂ),
      (QSys.mm (AC.Register.point z ▷ Qubits n) (QSys.mm (λ_ (Qubits n)).inv N)) (x, u) (x, v) =
      if z = x then N u v else 0 := fun z N => by
    have hinv : QSys.mm (λ_ (Qubits n)).inv N = qkron unitMat N := by
      ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; simp [QSys.mm_leftUnitor_inv, MatrixMap.submatrix, qkron, unitMat]
    have hpz : QSys.mm (AC.Register.point (C := QSys) z) unitMat =
        @Matrix.single (Bits n) (Bits n) ℂ (Qubits n).decEq (Qubits n).decEq _ z z (unitMat PUnit.unit PUnit.unit) :=
      @QSys.prepare_map (Bits n) (Qubits n).fintype (Qubits n).decEq z unitMat
    rw [hinv]
    simp only [qroute_simps, hpz]
    simp only [qkron, Matrix.kroneckerMap_apply, Matrix.single_apply, unitMat]
    by_cases hzx : z = x <;> simp [hzx]
  have hL : (∑ z : Bits n,
      (QSys.mm (AC.Register.point z ▷ Qubits n)
        (QSys.mm (λ_ (Qubits n)).inv
          (QSys.mm (λ_ (Qubits n)).hom
            (QSys.select (L := 𝟙_ QSys) (R := Qubits n) z
              (QSys.mm ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
                (QSys.mm (eprN n) unitMat)))))) (x, u) (x, v)) =
      (QSys.mm (λ_ (Qubits n)).hom
        (QSys.select (L := 𝟙_ QSys) (R := Qubits n) x
          (QSys.mm ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (QSys.mm (eprN n) unitMat)))) u v := by
    simp_rw [hpoint]
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp
  have hR : (∑ z : Bits n,
      invCard (Bits n) *
        (QSys.mm (AC.Register.point z ▷ Qubits n)
          (QSys.mm (λ_ (Qubits n)).inv
            (QSys.mm (prepBB84 z θ) unitMat))) (x, u) (x, v)) =
      invCard (Bits n) * (QSys.mm (prepBB84 x θ) unitMat) u v := by
    simp_rw [hpoint]
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp
  change _ = invCard (Bits n) * _
  rw [← hL, ← hR]
  rw [Finset.mul_sum] at hEntry
  simpa only [QSys.mm_comp, LinearMap.comp_apply,
    show (@Finset.univ (Bits n) (Fintype.ofFinite (Bits n))) = @Finset.univ (Bits n) Pi.instFintype from
      congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)] using hEntry

private theorem single_trace {A : QSys} (a₁ a₂ : A.carrier) :
    let _ := A.fintype; let _ := A.decEq
    (Matrix.single a₁ a₂ (1 : ℂ) : Matrix A A ℂ).trace = if a₁ = a₂ then 1 else 0 := by
  let _ := A.fintype; let _ := A.decEq
  simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, and_self]
    rw [Finset.sum_eq_single a₁ (fun z _ hz => by simp [hz.symm]) (by simp)]
    simp
  · simp only [ha, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ => by
      by_cases h1 : a₁ = z
      · subst h1; simp [Ne.symm ha]
      · simp [h1]

private theorem qkron_sum_left {A B : QSys} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix A A ℂ) (N : Matrix B B ℂ) :
    qkron (∑ i ∈ s, f i) N = ∑ i ∈ s, qkron (f i) N := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem qkron_sum_right {A B : QSys} {ι : Type*} (s : Finset ι)
    (M : Matrix A A ℂ) (f : ι → Matrix B B ℂ) :
    qkron M (∑ i ∈ s, f i) = ∑ i ∈ s, qkron M (f i) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem zero_qkron {A B : QSys} (N : Matrix B B ℂ) :
    qkron (0 : Matrix A A ℂ) N = 0 := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [qkron]

private theorem qkron_zero {A B : QSys} (M : Matrix A A ℂ) :
    qkron M (0 : Matrix B B ℂ) = 0 := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [qkron]

private theorem measOrSample1_pull_left {n : ℕ} {A D : QSys} (taken : Bool) (θ : Bits n)
    (f : 𝟙_ QSys ⟶ A) (k : Bits n → (𝟙_ QSys ⟶ D)) :
    measOrSample1 taken θ (fun y => (λ_ (𝟙_ QSys)).inv ≫ (f ⊗ₘ k y)) =
    measOrSample1 taken θ k ≫ (λ_ D).inv ≫ (f ▷ D) := by
  let _ := A.fintype; let _ := A.decEq; let _ := D.fintype; let _ := D.decEq
  have h1 : ∀ y : Bits n, (λ_ (𝟙_ QSys)).inv ≫ (f ⊗ₘ k y) = k y ≫ (λ_ D).inv ≫ (f ▷ D) := by
    intro y
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
      ← CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  cases taken
  · simp only [measOrSample1, Bool.false_eq_true, ↓reduceIte, Category.assoc]
    congr 1
    apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
    refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.mm_sample, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun y _ => ?_
    congr 1
    change QSys.mm ((λ_ (𝟙_ QSys)).inv ≫ (f ⊗ₘ k y)) _ = QSys.mm (k y ≫ (λ_ D).inv ≫ (f ▷ D)) _
    rw [h1 y]
  · simp only [measOrSample1, ↓reduceIte]
    apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
    refine mm_ext fun a₁ a₂ => ?_
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change QSys.mm ((λ_ (𝟙_ QSys)).inv ≫ (f ⊗ₘ k y)) _ = QSys.mm (k y ≫ (λ_ D).inv ≫ (f ▷ D)) _
    rw [h1 y]

/-- `takeAQ` followed by measuring `Q.1` in `θ` (and `measOrSample1 takenB θ'` on `Q.2`) equals
sampling `x` uniformly, outputting `prepBB84 x θ` on `qOut`, and running `measOrSample1 takenB θ'`
on `Q.2`. -/
theorem takeAQ_measOrSample2 {n : ℕ} {D : QSys} (takenB : Bool) (θ θ' : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) :
    takeAQ n ≫ (Qubits n ◁ measOrSample2 true takenB θ θ' k) =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 false takenB θ θ' (fun x y =>
        (λ_ (𝟙_ QSys)).inv ≫ (prepBB84 x θ ⊗ₘ k x y)) := by
  let _ := D.fintype; let _ := D.decEq
  let _ := (Qubits n).fintype; let _ := (Qubits n).decEq
  simp only [takeAQ, measOrSample2, ↓reduceIte, Bool.false_eq_true, Category.assoc]
  congr 1
  apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
  rw [single_pair]
  simp only [QSys.mm_comp, LinearMap.comp_apply, qroute_simps]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, one_smul]
    have hsel_eq : ∀ x : Bits n,
        ∑ u₁ : (Qubits n).carrier, ∑ u₂ : (Qubits n).carrier,
          ∑ v₁ : (Qubits n).carrier, ∑ v₂ : (Qubits n).carrier,
            eprEntry n u₁ v₁ u₂ v₂ •
              (measDiag θ u₁ u₂ x • Matrix.single v₁ v₂ (1 : ℂ)) =
        invCard (Bits n) • QSys.mm (prepBB84 x θ) unitMat := by
      intro x
      rw [show @invCard (Bits n) (Qubits n).fintype = @invCard (Bits n) Pi.instFintype from
        congrArg (@invCard (Bits n)) (Subsingleton.elim _ _)]
      rw [← eprN_meas_select θ x]
      conv_rhs => rw [epr_decomp n]
      simp only [map_sum, map_smul, QSys.mm_comp, LinearMap.comp_apply, qroute_simps]
      refine Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun u₂ _ =>
        Finset.sum_congr rfl fun v₁ _ =>
        Finset.sum_congr rfl fun v₂ _ => ?_
      congr 1
    have hL :
        QSys.mm (Qubits n ◁ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (fun x => (λ_ (Qubits n)).hom ≫ measOrSample1 takenB θ' (k x)))
          (QSys.mm (α_ (Qubits n) (Qubits n) (Qubits n)).hom
            (qkron (QSys.mm (β_ (Qubits n) (Qubits n)).hom (QSys.mm (eprN n) unitMat))
              (Matrix.single b₁ b₂ (1 : ℂ)))) =
        ∑ x : Bits n,
          qkron (invCard (Bits n) • QSys.mm (prepBB84 x θ) unitMat)
            (QSys.mm (measOrSample1 takenB θ' (k x)) (Matrix.single b₁ b₂ 1)) := by
      rw [epr_decomp n]
      simp only [qkron_sum_left, smul_qkron, map_sum, map_smul, qroute_simps, QSys.register_case,
        QSys.mm_case, QSys.caseMap, LinearMap.sum_apply, LinearMap.comp_apply, QSys.mm_comp,
        qkron_sum_right]
      trans ∑ x : Bits n,
        qkron (∑ u₁ : (Qubits n).carrier, ∑ u₂ : (Qubits n).carrier,
            ∑ v₁ : (Qubits n).carrier, ∑ v₂ : (Qubits n).carrier,
              eprEntry n u₁ v₁ u₂ v₂ •
                (measDiag θ u₁ u₂ x • Matrix.single v₁ v₂ (1 : ℂ)))
          (QSys.mm (measOrSample1 takenB θ' (k x)) (Matrix.single b₁ b₂ 1))
      · ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simp only [measDiag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        conv_rhs =>
          simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
        rw [select_qkron_left, map_smul]
        simp only [qkron, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
        rw [hsel_eq x, smul_qkron]
    rw [hL]
    simp only [QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
    rw [measOrSample1_pull_left, QSys.mm_comp, LinearMap.comp_apply, QSys.mm_comp, LinearMap.comp_apply]
    have hinv : QSys.mm (λ_ D).inv (QSys.mm (measOrSample1 takenB θ' (k x)) (Matrix.single b₁ b₂ 1)) =
        qkron unitMat (QSys.mm (measOrSample1 takenB θ' (k x)) (Matrix.single b₁ b₂ 1)) := by
      ext ⟨⟨⟩, u⟩ ⟨⟨⟩, v⟩; simp [QSys.mm_leftUnitor_inv, MatrixMap.submatrix, qkron, unitMat]
    rw [hinv]
    simp only [qroute_simps]
    exact congrArg (· • _) (congrArg (@invCard (Bits n)) (Subsingleton.elim _ _))
  · simp only [ha, ↓reduceIte, zero_smul]

/-- `takeBQ` followed by measuring `Q.2` in `θ'` (and `measOrSample1 takenA θ` on `Q.1`) equals
sampling `y` uniformly, outputting `prepBB84 y θ'` on `qOut`, and running `measOrSample1 takenA θ`
on `Q.1`. -/
theorem takeBQ_measOrSample2 {n : ℕ} {D : QSys} (takenA : Bool) (θ θ' : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) :
    takeBQ n ≫ (Qubits n ◁ measOrSample2 takenA true θ θ' k) =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 takenA false θ θ' (fun x y =>
        (λ_ (𝟙_ QSys)).inv ≫ (prepBB84 y θ' ⊗ₘ k x y)) := by
  let _ := D.fintype; let _ := D.decEq
  let _ := (Qubits n).fintype; let _ := (Qubits n).decEq
  simp only [takeBQ, measOrSample2, Category.assoc]
  congr 1
  have h1 : ∀ (x : Bits n),
      (AC.Affine.discard (Qubits n) ≫ eprN n) ≫ (β_ (Qubits n) (Qubits n)).hom ≫
        (Qubits n ◁ measOrSample1 true θ' (k x)) =
      AC.Affine.discard (Qubits n) ≫
        ACLang.sample (C := QSys) (Bits n) (fun y => (λ_ (𝟙_ QSys)).inv ≫ (prepBB84 y θ' ⊗ₘ k x y)) := by
    intro x
    simp only [Category.assoc]; congr 1
    apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
    refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
    have hsel_eq : ∀ y : Bits n,
        ∑ u₁ : (Qubits n).carrier, ∑ u₂ : (Qubits n).carrier,
          ∑ v₁ : (Qubits n).carrier, ∑ v₂ : (Qubits n).carrier,
            eprEntry n u₁ v₁ u₂ v₂ •
              (measDiag θ' u₁ u₂ y • Matrix.single v₁ v₂ (1 : ℂ)) =
        invCard (Bits n) • QSys.mm (prepBB84 y θ') unitMat := by
      intro y
      rw [show @invCard (Bits n) (Qubits n).fintype = @invCard (Bits n) Pi.instFintype from
        congrArg (@invCard (Bits n)) (Subsingleton.elim _ _)]
      rw [← eprN_meas_select θ' y]
      conv_rhs => rw [epr_decomp n]
      simp only [map_sum, map_smul, QSys.mm_comp, LinearMap.comp_apply, qroute_simps]
      refine Finset.sum_congr rfl fun u₁ _ =>
        Finset.sum_congr rfl fun u₂ _ =>
        Finset.sum_congr rfl fun v₁ _ =>
        Finset.sum_congr rfl fun v₂ _ => ?_
      congr 1
    simp only [QSys.mm_comp, LinearMap.comp_apply, measOrSample1, ↓reduceIte,
      QSys.register_case, QSys.mm_sample, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum]
    change _ = ∑ y : Bits n, invCard (Bits n) • _
    rw [show Matrix.single PUnit.unit PUnit.unit (1 : ℂ) = unitMat from rfl, epr_decomp n]
    simp only [map_sum, map_smul, qroute_simps, QSys.mm_comp, LinearMap.comp_apply,
      QSys.mm_case, QSys.caseMap, LinearMap.sum_apply, qkron_sum_right]
    trans ∑ y : Bits n,
      qkron (∑ u₁ : (Qubits n).carrier, ∑ u₂ : (Qubits n).carrier,
          ∑ v₁ : (Qubits n).carrier, ∑ v₂ : (Qubits n).carrier,
            eprEntry n u₁ v₁ u₂ v₂ •
              (measDiag θ' u₁ u₂ y • Matrix.single v₁ v₂ (1 : ℂ)))
        (QSys.mm (k x y) unitMat)
    · ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      simp only [measDiag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      conv_rhs =>
        simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun y _ => ?_
      rw [select_qkron_unit, map_smul]
      simp only [qkron, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun y _ => ?_
      rw [hsel_eq y, smul_qkron]
  have hqsr : ∀ (M : Matrix (Qubits n).carrier (Qubits n).carrier ℂ),
      qkron (X := Qubits n) (Y := Qubits n ⊗ Qubits n) M (QSys.mm (eprN n) unitMat) =
      ∑ u₁ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
        ∑ u₂ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
          ∑ v₁ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
            ∑ v₂ ∈ (@Finset.univ (Qubits n).carrier (Qubits n).fintype),
              eprEntry n u₁ v₁ u₂ v₂ •
                qkron (X := Qubits n) (Y := Qubits n ⊗ Qubits n) M
                  (qkron (X := Qubits n) (Y := Qubits n)
                    (@Matrix.single (Qubits n).carrier (Qubits n).carrier ℂ (Qubits n).decEq (Qubits n).decEq _ u₁ u₂ 1)
                    (@Matrix.single (Qubits n).carrier (Qubits n).carrier ℂ (Qubits n).decEq (Qubits n).decEq _ v₁ v₂ 1)) := fun M => by
    ext ⟨p₁, q₁, r₁⟩ ⟨p₂, q₂, r₂⟩
    rw [epr_decomp n]
    simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
  rw [single_pair]
  cases takenA
  · simp only [Bool.false_eq_true, ↓reduceIte, QSys.mm_comp, LinearMap.comp_apply, qroute_simps,
      QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
      measOrSample1, Finset.smul_sum]
    rw [hqsr]
    simp only [map_sum, map_smul, qroute_simps,
      Finset.smul_sum, smul_qkron, QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte, one_mul]
        trans ∑ x : Bits n, invCard (Bits n) •
          QSys.mm ((AC.Affine.discard (Qubits n) ≫ eprN n) ≫ (β_ (Qubits n) (Qubits n)).hom ≫
            (Qubits n ◁ measOrSample1 true θ' (k x))) (Matrix.single b₁ b₁ 1)
        · simp only [QSys.mm_comp, LinearMap.comp_apply, qroute_simps, ↓reduceIte, one_smul]
          rw [epr_decomp n]
          simp only [map_sum, map_smul, qroute_simps, Finset.smul_sum]
          ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, qkron,
            Matrix.kroneckerMap_apply, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
          simp only [measOrSample1, ↓reduceIte]
          rw [show @invCard (Bits n) (Qubits n).fintype = @invCard (Bits n) Pi.instFintype from
            congrArg (@invCard (Bits n)) (Subsingleton.elim _ _)]
          ring
        · refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
          rw [h1 x]
          simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.mm_sample, LinearMap.sum_apply,
            LinearMap.smul_apply, qroute_simps, ↓reduceIte, one_smul, Finset.smul_sum]
          refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun y _ => ?_
          congr 1
          simp [invCard, card_bits_any]
      · simp [hb]
    · simp only [ha, ↓reduceIte, zero_mul, zero_smul, Finset.sum_const_zero, qkron_zero, smul_zero]
  · simp only [↓reduceIte, QSys.mm_comp, LinearMap.comp_apply, qroute_simps,
      QSys.register_case, QSys.mm_case, QSys.caseMap, LinearMap.sum_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [↓reduceIte, one_smul]
      rw [hqsr]
      simp only [map_sum, map_smul, qroute_simps, QSys.mm_case, QSys.caseMap,
        LinearMap.sum_apply, LinearMap.comp_apply, QSys.mm_comp, qkron_sum_right]
      trans ∑ x : Bits n,
        (QSys.mm (measBB84 θ) (Matrix.single a₁ a₂ 1)) x x •
          QSys.mm ((AC.Affine.discard (Qubits n) ≫ eprN n) ≫ (β_ (Qubits n) (Qubits n)).hom ≫
            (Qubits n ◁ measOrSample1 true θ' (k x))) (Matrix.single b₁ b₁ 1)
      · simp only [QSys.mm_comp, LinearMap.comp_apply, qroute_simps, ↓reduceIte, one_smul]
        rw [epr_decomp n]
        simp only [map_sum, map_smul, qroute_simps, Finset.smul_sum]
        ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
        rw [select_qkron_left, map_smul]
        simp only [qkron, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
        rw [h1 x, select_qkron_left, map_smul]
        simp only [measOrSample1, Bool.false_eq_true, ↓reduceIte, QSys.mm_comp, LinearMap.comp_apply,
          QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, qroute_simps, ↓reduceIte,
          one_smul, Finset.smul_sum]
        refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun y _ => ?_
        exact congrArg (· • _) (congrArg (_ * ·) (congrArg (@invCard (Bits n)) (Subsingleton.elim _ _)))
    · simp only [hb, ↓reduceIte, zero_smul]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [select_qkron_left, map_smul]
      simp [measOrSample1, QSys.mm_comp, qroute_simps, hb]

/-- Adversarial `B.Start` measurement identity: `prepAdvQ` followed by measuring `Q.1` in `θ` and
`Q.2` in `θ'` equals `measOrSample2 takenA takenB θ θ'` with `y` flipped by `mdiFlip · θ' b a`. -/
theorem prepAdvQ_measOrSample2 {n : ℕ} {D : QSys} (takenA takenB : Bool) (θ θ' b a : Bits n)
    (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) :
    prepAdvQ n takenA takenB b a ≫
      AC.Register.case (L := 𝟙_ QSys) (R := Qubits n) (eprMeasAQ θ)
        (fun x' => (λ_ (Qubits n)).hom ≫
          AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            ((λ_ (Qubits n)).inv ≫ eprMeasBQ θ')
            (fun y' => (λ_ (𝟙_ QSys)).hom ≫ k x' y')) =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 takenA takenB θ θ' (fun x y => k x (mdiFlip y θ' b a)) := by
  have hB : ∀ (x' : Bits n),
      (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n) ≫
        AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
          ((λ_ (Qubits n)).inv ≫ eprMeasBQ θ')
          (fun y' => (λ_ (𝟙_ QSys)).hom ≫ k x' y') =
      measOrSample1 takenB θ' (fun y => k x' (mdiFlip y θ' b a)) := by
    intro x'
    have hinner :
        AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
          ((λ_ (Qubits n)).inv ≫ eprMeasBQ θ')
          (fun y' => (λ_ (𝟙_ QSys)).hom ≫ k x' y') =
        measOrSample1 true θ' (k x') := by
      simp only [measOrSample1, ↓reduceIte, eprMeasBQ]
      refine congrArg (fun f => AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys) f _) ?_
      rw [whiskerLeft_comp, ← Category.assoc,
        ← CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
    rw [hinner]
    cases takenB
    · simp only [Bool.false_eq_true, ↓reduceIte, maxMixedN_measOrSample1]
      simp only [measOrSample1, Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact (sample_reindex (mdiFlipEquiv θ' b a) (k x')).symm
    · simp only [↓reduceIte, pauliN_measOrSample1]
  simp only [prepAdvQ, eprMeasAQ, measOrSample2]
  cases takenA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [AC.Register.comp_case]
    have hcomm :
        (𝟙_ QSys ◁ ((AC.Affine.discard (Qubits n) ≫ maxMixedN n) ⊗ₘ
            (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n))) ≫
          ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ (measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv) =
        ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
          (maxMixedN n ▷ Qubits n) ≫ (measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv) ≫
          (𝟙_ QSys ◁ (AC.reg QSys (Bits n) ◁
            (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n))) := by
      qroute
    have hstep :
        AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((𝟙_ QSys ◁ ((AC.Affine.discard (Qubits n) ≫ maxMixedN n) ⊗ₘ
              (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n))) ≫
            ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ (measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv))
          (fun x' => (λ_ (Qubits n)).hom ≫
            AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
              ((λ_ (Qubits n)).inv ≫ eprMeasBQ θ')
              (fun y' => (λ_ (𝟙_ QSys)).hom ≫ k x' y')) =
        ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n)) ≫
          AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
            ((maxMixedN n ▷ Qubits n) ≫ (measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
            (fun x' => (λ_ (Qubits n)).hom ≫ measOrSample1 takenB θ' (fun y => k x' (mdiFlip y θ' b a))) := by
      rw [AC.Register.comp_case]
      symm
      refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys))
        (q := if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n)
        (by
          simp only [Category.assoc] at hcomm ⊢
          rw [hcomm, MonoidalCategory.tensorHom_def, id_whiskerRight, Category.id_comp]) fun x' => ?_
      rw [← Category.assoc]
      have hlu : (𝟙 (𝟙_ QSys) ⊗ₘ (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n)) ≫
          (λ_ (Qubits n)).hom =
          (λ_ (Qubits n)).hom ≫ (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n) := by
        qroute
      rw [hlu, Category.assoc, hB x']
    rw [hstep, Category.assoc]
    congr 1; congr 1
    let _ := D.fintype; let _ := D.decEq
    apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
    refine mm_ext fun ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ => ?_
    rw [show (Matrix.single (PUnit.unit, b₁) (PUnit.unit, b₂) (1 : ℂ) :
        Matrix (𝟙_ QSys ⊗ Qubits n : QSys) _ ℂ) =
        qkron (Matrix.single PUnit.unit PUnit.unit 1) (Matrix.single b₁ b₂ 1) from
      single_pair (A := 𝟙_ QSys) (B := Qubits n) PUnit.unit PUnit.unit b₁ b₂]
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
      QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, qroute_simps]
    have hmeas_unif : QSys.mm (measBB84 θ) (QSys.mm (maxMixedN n) unitMat) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
      rw [show (unitMat : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) = Matrix.single PUnit.unit PUnit.unit 1 from rfl,
        mm_maxMixedN]
      change (bu θ).val * ((((2 : ℝ) ^ n)⁻¹ : ℂ) • 1) * (bu θ).valᴴ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 1
      have hU := (bu θ).prop
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
      exact hU
    rw [hmeas_unif, Finset.smul_sum]
    refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
    rw [select_qkron_left, map_smul]
    simp [invCard]
  · simp only [↓reduceIte]
    rw [AC.Register.comp_case, AC.Register.comp_case]
    symm
    refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys))
      (q := if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n)
      (by qroute) fun x' => ?_
    rw [← Category.assoc]
    have hlu : (𝟙 (𝟙_ QSys) ⊗ₘ (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n)) ≫
        (λ_ (Qubits n)).hom =
        (λ_ (Qubits n)).hom ≫ (if takenB then pauliN b a else AC.Affine.discard (Qubits n) ≫ maxMixedN n) := by
      qroute
    rw [hlu, Category.assoc, hB x']

/-! ## Stage S1a: Exact real-world simulation (`obs_real_eq_both`) -/

theorem sample_const {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {D : QSys}
    (g : 𝟙_ QSys ⟶ D) :
    ACLang.sample (C := QSys) X (fun _ => g) = g := by
  let _ := D.fintype; let _ := D.decEq
  apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
  simp only [QSys.mm_sample, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invCard]
  have hne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hne, one_smul]

theorem sample_comm {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {D : QSys}
    (k : X → Y → (𝟙_ QSys ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => ACLang.sample (C := QSys) Y (fun y => k x y)) =
    ACLang.sample (C := QSys) Y (fun y => ACLang.sample (C := QSys) X (fun x => k x y)) := by
  let _ := D.fintype; let _ := D.decEq
  apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
  simp only [QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

/-! ## Fusing the real world (`post` on `[MDI_MEAS, [AUTH1, [AUTH1_BA, AUTH1_BA]]]`) -/

section RealFusion

variable (n m k ℓ t : ℕ)

/-- Fused `ba ‖ vb`. -/
abbrev baVbSys :
    HSystem (QIface.empty (C := QSys))
      (((QIface.ofCIface (AUTH1_BA.H (C := QSys) (BobMsg n))).sum (QIface.ofCIface (AUTH1_BA.H (C := QSys) Bool))).sum
        ((QIface.ofCIface (AUTH1_BA.E (C := QSys) (BobMsg n))).sum (QIface.ofCIface (AUTH1_BA.E (C := QSys) Bool)))) :=
  (HSystem.par (auth1BAHsys (BobMsg n)) (auth1BAHsys Bool)).relabel (qMid _ _ _ _)

/-- Fused `ab ‖ (ba ‖ vb)`. -/
abbrev abBaVbSys :
    HSystem (QIface.empty (C := QSys))
      (((QIface.ofCIface (AUTH1.H (C := QSys) (AliceMsg n m k ℓ t))).sum
          ((QIface.ofCIface (AUTH1_BA.H (C := QSys) (BobMsg n))).sum (QIface.ofCIface (AUTH1_BA.H (C := QSys) Bool)))).sum
        ((QIface.ofCIface (AUTH1.E (C := QSys) (AliceMsg n m k ℓ t))).sum
          ((QIface.ofCIface (AUTH1_BA.E (C := QSys) (BobMsg n))).sum (QIface.ofCIface (AUTH1_BA.E (C := QSys) Bool))))) :=
  (HSystem.par (auth1Hsys (AliceMsg n m k ℓ t)) (baVbSys n)).relabel (qMid _ _ _ _)

/-- Fused `[MDI_MEAS, [AUTH1, [AUTH1_BA, AUTH1_BA]]]` as a single `HSystem` on `HAssump ⊕ EPost`. -/
abbrev assumpSys : HSystem (QIface.empty (C := QSys)) ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)) :=
  (HSystem.par (MDI_MEAS.hsys n) (abBaVbSys n m k ℓ t)).relabel (qMid _ _ _ _)

private def baseUnsumHom {H E : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) (H.sum E)) :
    AC.Resource.Hom (R.res.restrict (sumFlatRel (AC.Relabel.id H.iface) (AC.Relabel.id E.iface)))
      (QIface.unsum R.res) :=
  ((AC.restrictCongrIso _ (QIface.sumRelabel H E)
    (fun j => by rcases j with h | e <;> rfl) R.res).trans (unsumIso R.res)).toHom

/-- Exact simulation from `assumpSys` to `assumpRes.toRes`. -/
def assumpSysHom :
    AC.Resource.Hom
      ((assumpSys n m k ℓ t).res.restrict (sumFlatRel (hAssumpRel n m k ℓ t) (ePostRel n m k ℓ t)))
      (assumpRes n m k ℓ t).toRes :=
  pairFusedHom (baseUnsumHom (MDI_MEAS.hsys n))
    (pairFusedHom (auth1HsysHom (AliceMsg n m k ℓ t))
      (pairFusedHom (auth1BAHsysHom (BobMsg n)) (auth1BAHsysHom Bool)))

private abbrev postAssocIn :
    QRelabel ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))
      ((AAssump n m k ℓ t).sum ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))) where
  f | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr (.inl a)) => .inl (.inr (.inl (.inl a)))
    | .inl (.inr (.inr (.inl a))) => .inl (.inr (.inr (.inl (.inl a))))
    | .inl (.inr (.inr (.inr a))) => .inl (.inr (.inr (.inr (.inl a))))
    | .inr (.inl (.inl b)) => .inl (.inl (.inr b))
    | .inr (.inl (.inr (.inl b))) => .inl (.inr (.inl (.inr b)))
    | .inr (.inl (.inr (.inr (.inl b)))) => .inl (.inr (.inr (.inl (.inr b))))
    | .inr (.inl (.inr (.inr (.inr b)))) => .inl (.inr (.inr (.inr (.inr b))))
    | .inr (.inr e) => .inr e
  hQ j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl
  hqIn j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl
  hA j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl
  hqOut j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl

private abbrev postMidSwap :
    QRelabel ((KeyA ℓ).sum ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)))
      ((BAssump n m k ℓ t).sum ((KeyA ℓ).sum (EPost n m k ℓ t))) where
  f | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr e) => .inr (.inr e)
  hQ j := by rcases j with b | a | e <;> rfl
  hqIn j := by rcases j with b | a | e <;> rfl
  hA j := by rcases j with b | a | e <;> rfl
  hqOut j := by rcases j with b | a | e <;> rfl

private abbrev postOut :
    QRelabel ((KeyB ℓ).sum ((KeyA ℓ).sum (EPost n m k ℓ t))) (PostI n m k ℓ t) where
  f | .inl (.inl a) => .inr (.inl a) | .inl (.inr b) => .inl b | .inr e => .inr (.inr e)
  hQ j := by rcases j with (a | b) | e <;> rfl
  hqIn j := by rcases j with (a | b) | e <;> rfl
  hA j := by rcases j with (a | b) | e <;> rfl
  hqOut j := by rcases j with (a | b) | e <;> rfl

/-- The real world of `post` fused into one flat `HSystem`. -/
abbrev realSys : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) :=
  ((HSystem.besideL (post.bob.hsys n m k ℓ t)
      ((HSystem.besideL (post.alice.hsys n m k ℓ t)
          ((assumpSys n m k ℓ t).relabel (postAssocIn n m k ℓ t))).relabel
        (postMidSwap n m k ℓ t))).relabel (postOut n m k ℓ t))

/-- Exact simulation from `realSys` to the categorical real world of `post`. -/
def realFusedHom :
    AC.Resource.Hom ((realSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      (AC.attach ((post n m k ℓ t).parL (EPostIface n m k ℓ t)) (assumpRes n m k ℓ t).toRes) := by
  let ρin : AC.Relabel (HAssumpIface n m k ℓ t) (AAssumpIface n m k ℓ t ⊕ᵢ BAssumpIface n m k ℓ t) :=
    { f := fun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr (.inl a)) => .inr (.inl (.inl a))
        | .inl (.inr (.inr (.inl a))) => .inr (.inr (.inl (.inl a)))
        | .inl (.inr (.inr (.inr a))) => .inr (.inr (.inr (.inl a)))
        | .inr (.inl b) => .inl (.inr b)
        | .inr (.inr (.inl b)) => .inr (.inl (.inr b))
        | .inr (.inr (.inr (.inl b))) => .inr (.inr (.inl (.inr b)))
        | .inr (.inr (.inr (.inr b))) => .inr (.inr (.inr (.inr b))),
      hIn := fun j => by rcases j with (a | a | a | a) | (b | b | b | b) <;> rfl,
      hOut := fun j => by rcases j with (a | a | a | a) | (b | b | b | b) <;> rfl }
  let ρout : AC.Relabel ((KeyA ℓ).iface ⊕ᵢ (KeyB ℓ).iface) (KeyH ℓ).iface :=
    { f := id, hIn := fun x => by cases x <;> rfl, hOut := fun x => by cases x <;> rfl }
  let mA : AC.Relabel (AAssumpIface n m k ℓ t) (AAssump n m k ℓ t).iface :=
    { f := id, hIn := fun j => by rcases j with a | a | a | a <;> rfl,
      hOut := fun j => by rcases j with a | a | a | a <;> rfl }
  let mB : AC.Relabel (BAssumpIface n m k ℓ t) (BAssump n m k ℓ t).iface :=
    { f := id, hIn := fun j => by rcases j with b | b | b | b <;> rfl,
      hOut := fun j => by rcases j with b | b | b | b <;> rfl }
  let idA : AC.Relabel (KeyA ℓ).iface (KeyA ℓ).iface := AC.Relabel.id _
  let idB : AC.Relabel (KeyB ℓ).iface (KeyB ℓ).iface := AC.Relabel.id _
  have hpost : post n m k ℓ t =
      (AC.Converter.relay ρin).comp
      ((((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).comp
        (AC.Converter.parR (KeyA ℓ).iface (post.bob n m k ℓ t))).comp
        (AC.Converter.relay ρout)) := by
    rw [post]; rfl
  rw [hpost]
  let R0 := (assumpSys n m k ℓ t).relabel (postAssocIn n m k ℓ t)
  let R1 := HSystem.besideL (post.alice.hsys n m k ℓ t) R0
  let R2 := R1.relabel (postMidSwap n m k ℓ t)
  let R3 := HSystem.besideL (post.bob.hsys n m k ℓ t) R2
  let Z0 := (assumpRes n m k ℓ t).toRes.restrict (AC.Relabel.sum ρin (AC.Relabel.id (EPostIface n m k ℓ t)))
  let Z0assoc := Z0.restrict (AC.Relabel.assoc (AAssumpIface n m k ℓ t) (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t))
  let eSum : AC.Relabel (BAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)
      ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface :=
    { f := id, hIn := fun j => by rcases j with (b | b | b | b) | (e | e | e | e) <;> rfl,
      hOut := fun j => by rcases j with (b | b | b | b) | (e | e | e | e) <;> rfl }
  let eSumA : AC.Relabel ((KeyA ℓ).iface ⊕ᵢ EPostIface n m k ℓ t)
      ((KeyA ℓ).sum (EPost n m k ℓ t)).iface :=
    { f := id, hIn := fun j => by rcases j with a | (e | e | e | e) <;> rfl,
      hOut := fun j => by rcases j with a | (e | e | e | e) <;> rfl }
  let h0 : AC.Resource.Hom
      (R0.res.restrict (QIface.sumRelabel (AAssump n m k ℓ t) ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))))
      (Z0assoc.restrict (AC.Relabel.sum mA eSum)) :=
    ((((HSystem.relabelIso (assumpSys n m k ℓ t) (postAssocIn n m k ℓ t)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _
          ((sumFlatRel (hAssumpRel n m k ℓ t) (ePostRel n m k ℓ t)).comp
            ((AC.Relabel.sum ρin (AC.Relabel.id _)).comp
              ((AC.Relabel.assoc _ _ _).comp (AC.Relabel.sum mA eSum))))
          (fun j => by rcases j with (a | a | a | a) | ((b | b | b | b) | (e | e | e | e)) <;> rfl) _).trans
        ((AC.restrictRestrictIso _ _ _).symm))).toHom.comp
    (((assumpSysHom n m k ℓ t).restrict _).comp
      (((AC.restrictRestrictIso _ _ _).symm).trans
        ((AC.restrictRestrictIso _ _ _).symm)).toHom)
  let h1a : AC.Resource.Hom
      (R1.res.restrict (QIface.sumRelabel (KeyA ℓ) ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))))
      (AC.attach ((post.alice.hsys n m k ℓ t).conv.parL ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
        ((Z0assoc.restrict (AC.Relabel.sum (AC.Relabel.id _) eSum)).restrict
          (AC.Relabel.sum mA (AC.Relabel.id _)))) :=
    (HSystem.besideLHom (post.alice.hsys n m k ℓ t) R0).comp
      (AC.Resource.Hom.under _ (h0.comp
        ((AC.restrictCongrIso (AC.Relabel.sum mA eSum)
            ((AC.Relabel.sum (AC.Relabel.id _) eSum).comp (AC.Relabel.sum mA (AC.Relabel.id _)))
            (fun j => by rcases j with (a | a | a | a) | ((b | b | b | b) | (e | e | e | e)) <;> rfl)
            Z0assoc).trans
          (AC.restrictRestrictIso _ _ _).symm).toHom))
  let h1b : AC.Resource.Iso
      (AC.attach ((post.alice.hsys n m k ℓ t).conv.parL ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
        ((Z0assoc.restrict (AC.Relabel.sum (AC.Relabel.id _) eSum)).restrict
          (AC.Relabel.sum mA (AC.Relabel.id _))))
      (AC.attach ((post.alice n m k ℓ t).parL ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
        (Z0assoc.restrict (AC.Relabel.sum (AC.Relabel.id _) eSum))) :=
    (AC.restrictIdIso (AC.Relabel.sum idA (AC.Relabel.id _))
      (fun j => by rcases j with a | b <;> rfl) _).symm.trans
      (convOn_parL_iso (post.alice.hsys n m k ℓ t) mA idA _).symm
  let h1 := h1a.comp h1b.toHom
  let hpass := AC.parLPassIso (post.alice n m k ℓ t) eSum Z0assoc
  let hpar := AC.parLParLIso (post.alice n m k ℓ t) (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t) Z0
  let mMid : AC.Relabel ((KeyA ℓ).iface ⊕ᵢ ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
      ((BAssump n m k ℓ t).iface ⊕ᵢ ((KeyA ℓ).sum (EPost n m k ℓ t)).iface) :=
    { f := fun | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr e) => .inr (.inr e),
      hIn := fun j => by rcases j with b | a | e <;> rfl,
      hOut := fun j => by rcases j with b | a | e <;> rfl }
  let Z1 := AC.attach (((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).parL (EPostIface n m k ℓ t)) Z0
  let Z1swap := Z1.restrict (AC.Relabel.midSwap (KeyA ℓ).iface (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t))
  let h1' : AC.Resource.Hom
      (R2.res.restrict (QIface.sumRelabel (BAssump n m k ℓ t) ((KeyA ℓ).sum (EPost n m k ℓ t))))
      ((Z1swap.restrict (AC.Relabel.sum (AC.Relabel.id _) eSumA)).restrict
        (AC.Relabel.sum mB (AC.Relabel.id _))) :=
    ((((HSystem.relabelIso R1 (postMidSwap n m k ℓ t)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _ ((QIface.sumRelabel (KeyA ℓ) ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))).comp mMid)
          (fun j => by rcases j with b | a | e <;> rfl) _).trans
        (AC.restrictRestrictIso _ _ _).symm)).toHom.comp
    (((h1.comp hpass.toHom).restrict mMid).comp
      (((AC.restrictRestrictIso _ _ _).trans
        ((AC.restrictCongrIso _
            ((AC.Relabel.assocInv (KeyA ℓ).iface (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t)).comp
              ((AC.Relabel.midSwap (KeyA ℓ).iface (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t)).comp
                ((AC.Relabel.sum (AC.Relabel.id _) eSumA).comp (AC.Relabel.sum mB (AC.Relabel.id _)))))
            (fun j => by rcases j with (b | b | b | b) | (a | (e | e | e | e)) <;> rfl) _).trans
          ((AC.restrictRestrictIso _ _ _).symm))).trans
        (((hpar.symm.restrict _).trans
          ((AC.restrictRestrictIso _ _ _).symm)).trans
          (AC.restrictRestrictIso _ _ _).symm)).toHom)
  let h2a := (HSystem.besideLHom (post.bob.hsys n m k ℓ t) R2).comp (AC.Resource.Hom.under _ h1')
  let h2b : AC.Resource.Iso
      (AC.attach ((post.bob.hsys n m k ℓ t).conv.parL ((KeyA ℓ).sum (EPost n m k ℓ t)).iface)
        ((Z1swap.restrict (AC.Relabel.sum (AC.Relabel.id _) eSumA)).restrict
          (AC.Relabel.sum mB (AC.Relabel.id _))))
      (AC.attach ((post.bob n m k ℓ t).parL ((KeyA ℓ).sum (EPost n m k ℓ t)).iface)
        (Z1swap.restrict (AC.Relabel.sum (AC.Relabel.id _) eSumA))) :=
    (AC.restrictIdIso (AC.Relabel.sum idB (AC.Relabel.id _))
      (fun j => by rcases j with b | a <;> rfl) _).symm.trans
      (convOn_parL_iso (post.bob.hsys n m k ℓ t) mB idB _).symm
  let h2 := h2a.comp h2b.toHom
  let hpass2 := AC.parLPassIso (post.bob n m k ℓ t) eSumA Z1swap
  let hpar2 := AC.parRParLIso (post.bob n m k ℓ t) (KeyA ℓ).iface (EPostIface n m k ℓ t) Z1
  let mEnd : AC.Relabel ((KeyB ℓ).iface ⊕ᵢ ((KeyA ℓ).sum (EPost n m k ℓ t)).iface)
      (PostIface n m k ℓ t) :=
    { f := fun | .inl (.inl a) => .inr (.inl a) | .inl (.inr b) => .inl b | .inr e => .inr (.inr ((ePostRel n m k ℓ t).f e)),
      hIn := fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl,
      hOut := fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl }
  let hmid : AC.Resource.Hom
      ((realSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      ((AC.attach ((AC.Converter.parR (KeyA ℓ).iface (post.bob n m k ℓ t)).parL (EPostIface n m k ℓ t)) Z1).restrict
        (AC.Relabel.sum ρout (AC.Relabel.id (EPostIface n m k ℓ t)))) :=
    ((((HSystem.relabelIso R3 (postOut n m k ℓ t)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _ ((QIface.sumRelabel (KeyB ℓ) ((KeyA ℓ).sum (EPost n m k ℓ t))).comp mEnd)
          (fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl) _).trans
        (AC.restrictRestrictIso _ _ _).symm)).toHom.comp
    (((h2.comp hpass2.toHom).restrict mEnd).comp
      (((AC.restrictRestrictIso _ _ _).trans
        ((AC.restrictCongrIso _
            ((AC.Relabel.midSwapInv (KeyA ℓ).iface (KeyB ℓ).iface (EPostIface n m k ℓ t)).comp
              (AC.Relabel.sum ρout (AC.Relabel.id (EPostIface n m k ℓ t))))
            (fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl) _).trans
          ((AC.restrictRestrictIso _ _ _).symm))).trans
        (hpar2.symm.restrict _)).toHom)
  let hcomp1 := AC.compParLIso (AC.Converter.relay ρin)
    ((((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).comp
      (AC.Converter.parR (KeyA ℓ).iface (post.bob n m k ℓ t))).comp (AC.Converter.relay ρout))
    (EPostIface n m k ℓ t) (assumpRes n m k ℓ t).toRes
  let hrel1 := AC.relayParLIso ρin (EPostIface n m k ℓ t) (assumpRes n m k ℓ t).toRes
  let hcomp2 := AC.compParLIso
    (((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).comp
      (AC.Converter.parR (KeyA ℓ).iface (post.bob n m k ℓ t)))
    (AC.Converter.relay ρout) (EPostIface n m k ℓ t) Z0
  let hcomp3 := AC.compParLIso ((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t))
    (AC.Converter.parR (KeyA ℓ).iface (post.bob n m k ℓ t)) (EPostIface n m k ℓ t) Z0
  let hrel2 := AC.relayParLIso ρout (EPostIface n m k ℓ t)
    (AC.attach ((AC.Converter.parR (KeyA ℓ).iface (post.bob n m k ℓ t)).parL (EPostIface n m k ℓ t)) Z1)
  exact hmid.comp (hrel2.symm.toHom.comp ((AC.Resource.Iso.under _ hcomp3.symm).toHom.comp
    (hcomp2.symm.toHom.comp ((AC.Resource.Iso.under _ hrel1.symm).toHom.comp hcomp1.symm.toHom))))

end RealFusion

/-- Unique unit morphism `𝟙_ QSys ⟶ (realSys n m k ℓ t).Q`. -/
def realUnit (n m k ℓ t : ℕ) : 𝟙_ QSys ⟶ (realSys n m k ℓ t).Q :=
  (λ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ
    ((λ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ
      ((λ_ (𝟙_ QSys)).inv ≫
        (((λ_ (𝟙_ QSys)).inv ≫ ((λ_ (𝟙_ QSys)).inv ⊗ₘ 𝟙 (𝟙_ QSys))) ⊗ₘ 𝟙 (𝟙_ QSys))))))

/-- Pointwise classical state mapping from `RunState` (plus `x, y`) to `(realSys n m k ℓ t).S`.
When `s.measured = true`, `s.y` holds the Bell-corrected bits `yCorr`, so we recover Bob's
original prepared bits via `mdiFlip y s.θ' b a` (which is involutive by `mdiFlip_mdiFlip`). -/
def mkRealState {n m k ℓ t : ℕ} (s : RunState n m k ℓ t) (x y : Bits n) :
    (realSys n m k ℓ t).S :=
  let yOrig : Bits n :=
    if s.measured then
      match s.announced with
      | some (b, a) => mdiFlip y s.θ' b a
      | none => y
    else y
  let bobS : post.bob.State n :=
    { y := yOrig, θ' := s.θ', yCorr := if s.measured then y else zeroBits n,
      sentB := s.sentB, measured := s.measured, judged := s.judged }
  let aliceS : post.alice.State n m k ℓ t :=
    { x := x, θ := s.θ, π := s.π, pa := s.pa, au := s.au,
      aliceSent := s.aliceSent, answered := s.answered }
  let vbS : Option Bool × Bool :=
    (if s.judged then some (bobFinish (ℓ := ℓ) y s.θ' (aliceMsg x s.θ s.π s.pa s.au s.θ')).1 else none,
     s.vbDelivered)
  let baS : Option (BobMsg n) × Bool :=
    (if s.measured then some s.θ' else none, s.baDelivered)
  let abS : Option (AliceMsg n m k ℓ t) × Bool :=
    (if s.answered then some (aliceMsg x s.θ s.π s.pa s.au s.θ') else none, s.abDelivered)
  let mmS : MDI_MEAS.State n :=
    { prepA := if s.aliceSent then some (x, s.θ) else none,
      prepB := if s.sentB then some (yOrig, s.θ') else none,
      takenA := s.takenA, takenB := s.takenB,
      passArmed := s.passArmed, announced := s.announced }
  (bobS, (aliceS, (((vbS, baS), abS), mmS)))

/-- Quantum-to-classical simulation map `MDIRunBoth .real ⟶ realSys`:
if `s.measured = true`, discards `Q` and writes `mkRealState s s.x s.y`;
if `s.measured = false`, runs `measOrSample2 s.takenA s.takenB s.θ s.θ'` on `Q` and writes
`mkRealState s x y`. -/
def mapRunToReal (n m k ℓ t : ℕ) (s : RunState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q :=
  if s.measured then
    AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ realUnit n m k ℓ t ≫
      writeP (C := QSys) (mkRealState s s.x s.y) (realSys n m k ℓ t).Q
  else
    measOrSample2 s.takenA s.takenB s.θ s.θ' (fun x y =>
      realUnit n m k ℓ t ≫ writeP (C := QSys) (mkRealState s x y) (realSys n m k ℓ t).Q)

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
    congr 1
    exact congrArg (fun f => QSys.mm f _) (measOrSample1_comp takenB θ' (k x) g)
  · simp only [measOrSample2, ↓reduceIte]
    apply QSys.hom_ext; change QSys.mm _ = QSys.mm _
    refine mm_ext fun a₁ a₂ => ?_
    simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := congrArg (fun f => QSys.mm f (QSys.mm (λ_ (Qubits n)).hom
      (QSys.select (L := 𝟙_ QSys) (R := Qubits n) x
        (QSys.mm ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv) (Matrix.single a₁ a₂ 1)))))
      (measOrSample1_comp takenB θ' (k x) g)
    simpa only [QSys.mm_comp, LinearMap.comp_apply] using h

private theorem measOrSample2_pull_unit_left {n : ℕ} {A D : QSys} (takenA takenB : Bool)
    (θ θ' : Bits n) (f : 𝟙_ QSys ⟶ A) (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) :
    measOrSample2 takenA takenB θ θ' (fun x y => (λ_ (𝟙_ QSys)).inv ≫ (f ⊗ₘ k x y)) =
    measOrSample2 takenA takenB θ θ' k ≫ (λ_ D).inv ≫ (f ▷ D) := by
  have h : ∀ x y, (λ_ (𝟙_ QSys)).inv ≫ (f ⊗ₘ k x y) = k x y ≫ (λ_ D).inv ≫ (f ▷ D) := fun x y => by
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
      ← CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  simp_rw [h]
  exact measOrSample2_comp takenA takenB θ θ' k ((λ_ D).inv ≫ (f ▷ D))

private theorem measOrSample2_congr {n : ℕ} {D : QSys} (takenA takenB : Bool) (θ θ' : Bits n)
    {k₁ k₂ : Bits n → Bits n → (𝟙_ QSys ⟶ D)} (h : ∀ x y, k₁ x y = k₂ x y) :
    measOrSample2 takenA takenB θ θ' k₁ = measOrSample2 takenA takenB θ θ' k₂ := by
  have heq : k₁ = k₂ := funext fun x => funext fun y => h x y
  rw [heq]

local macro "post_qroute" : tactic =>
  `(tactic| (
    try dsimp only [MDI_MEAS.QState, post.alice.QState, post.bob.QState,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      MDI_MEAS.H, MDI_MEAS.A, MDI_MEAS.B, MDI_MEAS.E,
      PostI, EPost, KeyH, cod, codL, codR, realSys, assumpSys, abBaVbSys, baVbSys,
      HSystem.besideL, HSystem.relabel, HSystem.par, auth1Hsys, auth1BAHsys,
      post.alice.hsys, post.bob.hsys, MDI_MEAS.hsys]
    qroute [mapRunToReal, mkRealState, realUnit, takeNothingQ, prepHonestQ, prepAdvQ,
      eprMeasAQ, eprMeasBQ, eprResetQ]))

local macro "dsimp_real" : tactic =>
  `(tactic| dsimp only [MDIRunBoth, runBothHandle, realSys, assumpSys, abBaVbSys, baVbSys,
    HSystem.besideL, HSystem.relabel, HSystem.par, auth1Hsys, auth1BAHsys,
    post.alice.hsys, post.bob.hsys, MDI_MEAS.hsys, postOut, postMidSwap, postAssocIn, qMid])

local macro "eval_real" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind,
      HProg.eval_map, HProg.eval_bind, HProg.eval_pure, HProg.eval_meas, HProg.eval_draw,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
      Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some,
      ↓reduceIte, $xs,*]
    try dsimp only [PostI, KeyH, KeyA, KeyB, EPost, QIface.qOut, QIface.qIn, QIface.sum, QIface.ofCIface]))

private theorem runInv_step (mode : RunMode) (n m k ℓ t : ℕ)
    (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j) (s : RunState n m k ℓ t)
    (hs : runInv s) :
    HProg.All (fun r => runInv r.2) ((MDIRunBoth mode n m k ℓ t).handle j q s) := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsA, hmsS, hbaM, hanA, hanB, habAn, hjdM, hjdAb, hvbJ⟩
  rcases j with (a | b) | (e | e | e | e)
  · cases a <;> (dsimp only [MDIRunBoth, runBothHandle]; hprog_simp [runInv]; try split_ifs) <;> simp_all
  · cases b
    · dsimp only [MDIRunBoth, runBothHandle]
      cases measured
      · by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
        · simp only [Bool.not_false, ↓reduceIte, hHon]; hprog_simp [runInv]; simp_all
        · simp only [Bool.not_false, ↓reduceIte, hHon]
          cases announced <;> (hprog_simp [runInv]; simp_all)
      · hprog_simp [runInv]; simp_all
    · dsimp only [MDIRunBoth, runBothHandle]; hprog_simp [runInv]; split_ifs <;> simp_all
  · cases e <;> (dsimp only [MDIRunBoth, runBothHandle]; hprog_simp [runInv]; split_ifs) <;> simp_all
  · cases e <;> (dsimp only [MDIRunBoth, runBothHandle]; hprog_simp [runInv])
    · simp_all
    · simp_all; intro h; cases h <;> simp_all
  · cases e <;> (dsimp only [MDIRunBoth, runBothHandle]; hprog_simp [runInv])
    · simp_all
    · simp_all; intro h; cases h <;> simp_all
  · cases e <;> (dsimp only [MDIRunBoth, runBothHandle]; hprog_simp [runInv])
    · simp_all
    · simp_all; intro h; cases h <;> simp_all

/-- Rewrite the RHS of a step equation `(_ ⊗ₘ mapRunToReal s) ≫ realSys.stepM j` when `s.measured = false`
by pulling `measOrSample2` out before `realSys.stepM j`. -/
private theorem mapRunToReal_rhs_unmeas {n m k ℓ t : ℕ} {Q : Type} [CanHold QSys Q] {D : QSys}
    (q : Q) (s : RunState n m k ℓ t) (hm : s.measured = false)
    (step : packQ (C := QSys) Q none ⊗ AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q ⟶ D) :
    (writeQ (C := QSys) q none ⊗ₘ mapRunToReal n m k ℓ t s) ≫ step =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 s.takenA s.takenB s.θ s.θ' (fun x y =>
        ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ realUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkRealState s x y) (realSys n m k ℓ t).Q) ≫
        step) := by
  have hfac : ∀ x y,
      ((ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ realUnit n m k ℓ t)) ≫
      (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkRealState s x y) (realSys n m k ℓ t).Q) ≫ step =
      ((λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) q none ⊗ₘ
        (realUnit n m k ℓ t ≫ writeP (C := QSys) (mkRealState s x y) (realSys n m k ℓ t).Q))) ≫ step := fun x y => by
    have hρ : (ρ_ (𝟙_ QSys)).inv = (λ_ (𝟙_ QSys)).inv := by qroute
    rw [hρ, ← Category.assoc, Category.assoc ((λ_ (𝟙_ QSys)).inv),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  simp_rw [hfac]
  simp only [mapRunToReal, hm, Bool.false_eq_true, ↓reduceIte]
  rw [measOrSample2_comp, measOrSample2_pull_unit_left]
  simp only [← Category.assoc]
  congr 1
  rw [MonoidalCategory.tensorHom_def']
  change (𝟙_ QSys ◁ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

private theorem tensor_writeQ_measOrSample2 {n : ℕ} {Q : Type} [CanHold QSys Q] {D : QSys}
    (q : Q) (takenA takenB : Bool) (θ θ' : Bits n) (k : Bits n → Bits n → (𝟙_ QSys ⟶ D)) :
    (writeQ (C := QSys) q none ⊗ₘ measOrSample2 takenA takenB θ θ' k) =
    (λ_ (Qubits n ⊗ Qubits n)).hom ≫
      measOrSample2 takenA takenB θ θ' (fun x y =>
        (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) q none ⊗ₘ k x y)) := by
  rw [measOrSample2_pull_unit_left, MonoidalCategory.tensorHom_def']
  change (𝟙_ QSys ◁ _) ≫ _ = _
  rw [leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

/-- Rewrite the RHS of a step equation `(_ ⊗ₘ mapRunToReal s) ≫ realSys.stepM j` when `s.measured = true`. -/
private theorem mapRunToReal_rhs_meas {n m k ℓ t : ℕ} {Q : Type} [CanHold QSys Q] {D : QSys}
    (q : Q) (s : RunState n m k ℓ t) (hm : s.measured = true)
    (step : packQ (C := QSys) Q none ⊗ AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q ⟶ D) :
    (writeQ (C := QSys) q none ⊗ₘ mapRunToReal n m k ℓ t s) ≫ step =
    ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) ≫
      (ρ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ realUnit n m k ℓ t)) ≫
      (writeQ (C := QSys) q none ⊗ₘ writeP (C := QSys) (mkRealState s s.x s.y) (realSys n m k ℓ t).Q) ≫
      step := by
  simp only [mapRunToReal, hm, ↓reduceIte, ← Category.assoc]
  congr 1
  qroute

/-- Apply `R.step_written` under an arbitrary prefix `pre` without `erw` or unfolding `R`. -/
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

private class IsUnitObj (Q : QSys) where
  iso : Q ≅ 𝟙_ QSys

private instance : IsUnitObj (𝟙_ QSys) := ⟨Iso.refl _⟩
private instance {A B : QSys} [IsUnitObj A] [IsUnitObj B] : IsUnitObj (A ⊗ B) :=
  ⟨(MonoidalCategory.tensorIso IsUnitObj.iso IsUnitObj.iso).trans (λ_ _)⟩

private theorem realQ_unique {n m k ℓ t : ℕ} {X : QSys}
    (f g : X ⟶ 𝟙_ QSys ⊗ (realSys n m k ℓ t).Q) : f = g := by
  let iso : 𝟙_ QSys ⊗ (realSys n m k ℓ t).Q ≅ 𝟙_ QSys := IsUnitObj.iso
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

private theorem eq_of_realQ_prefix {n m k ℓ t : ℕ} {X : QSys} {A : Type} [CanHold QSys A]
    (p₁ p₂ : X ⟶ 𝟙_ QSys ⊗ (realSys n m k ℓ t).Q)
    (a₁ a₂ : A) (st₁ st₂ : (realSys n m k ℓ t).S) (ha : a₁ = a₂) (hs : st₁ = st₂) :
    p₁ ≫ (writeQ (C := QSys) a₁ none ⊗ₘ writeP (C := QSys) st₁ (realSys n m k ℓ t).Q) =
    p₂ ≫ (writeQ (C := QSys) a₂ none ⊗ₘ writeP (C := QSys) st₂ (realSys n m k ℓ t).Q) := by
  subst ha; subst hs; rw [realQ_unique p₁ p₂]

private theorem eq_unmeas_any {n m k ℓ t : ℕ} {A : Type} [CanHold QSys A]
    (p₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (realSys n m k ℓ t).Q)
    (a₁ a₂ : A) (st₁ st₂ : (realSys n m k ℓ t).S) (ha : a₁ = a₂) (hs : st₁ = st₂) :
    (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) a₁ none ⊗ₘ
      (realUnit n m k ℓ t ≫ writeP (C := QSys) st₁ (realSys n m k ℓ t).Q)) =
    p₂ ≫ (writeQ (C := QSys) a₂ none ⊗ₘ writeP (C := QSys) st₂ (realSys n m k ℓ t).Q) := by
  rw [show (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) a₁ none ⊗ₘ
        (realUnit n m k ℓ t ≫ writeP (C := QSys) st₁ (realSys n m k ℓ t).Q)) =
      ((λ_ (𝟙_ QSys)).inv ≫ (𝟙 (𝟙_ QSys) ⊗ₘ realUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) a₁ none ⊗ₘ writeP (C := QSys) st₁ (realSys n m k ℓ t).Q) from by
    rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]]
  exact eq_of_realQ_prefix _ p₂ a₁ a₂ st₁ st₂ ha hs

private theorem eq_meas_any {n m k ℓ t : ℕ} {A : Type} [CanHold QSys A]
    (p₂ : 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (realSys n m k ℓ t).Q)
    (a₁ a₂ : A) (st₁ st₂ : (realSys n m k ℓ t).S) (ha : a₁ = a₂) (hs : st₁ = st₂) :
    (writeQ (C := QSys) a₁ none ⊗ₘ
      (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ realUnit n m k ℓ t ≫
        writeP (C := QSys) st₁ (realSys n m k ℓ t).Q)) =
    p₂ ≫ (writeQ (C := QSys) a₂ none ⊗ₘ writeP (C := QSys) st₂ (realSys n m k ℓ t).Q) := by
  rw [show (writeQ (C := QSys) a₁ none ⊗ₘ
        (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ realUnit n m k ℓ t ≫
          writeP (C := QSys) st₁ (realSys n m k ℓ t).Q)) =
      (𝟙 (𝟙_ QSys) ⊗ₘ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ realUnit n m k ℓ t)) ≫
        (writeQ (C := QSys) a₁ none ⊗ₘ writeP (C := QSys) st₁ (realSys n m k ℓ t).Q) from by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]]
  exact eq_of_realQ_prefix _ p₂ a₁ a₂ st₁ st₂ ha hs

/-- Init simulation `MDIRunBoth .real ⟶ realSys`. -/
private theorem realSim_init (n m k ℓ t : ℕ) :
    ((MDIRunBoth .real n m k ℓ t).init.eval
      (fun s => mapRunToReal n m k ℓ t s)) =
    (realSys n m k ℓ t).init.eval
      (fun s => writeP (C := QSys) s (realSys n m k ℓ t).Q) := by
  dsimp only [MDIRunBoth, runInit, realSys, assumpSys, abBaVbSys, baVbSys,
    HSystem.besideL, HSystem.relabel, HSystem.par, auth1Hsys, auth1BAHsys,
    post.alice.hsys, post.bob.hsys, MDI_MEAS.hsys]
  hprog_simp [mapRunToReal, mkRealState, measOrSample2, measOrSample1,
    AUTH1.init.eq_def, AUTH1_BA.init.eq_def, MDI_MEAS.init.eq_def,
    post.alice.init.eq_def, post.bob.init.eq_def]
  have hvac : ∀ {D : QSys} (f : 𝟙_ QSys ⟶ D),
      (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n) ≫
        (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫
          AC.Affine.discard (Qubits n) ≫ f = f := fun f => by qroute
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; arg 2; ext θ'; arg 2; ext x; arg 2; ext y
    rw [hvac]
  -- Commute `(θ, π, pa, au, θ', x, y)` to match `realSys.init` (`(y, θ', x, θ, π, pa, au)`)
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au; arg 2; ext θ'
    rw [sample_comm (X := Bits n) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa; arg 2; ext au
    rw [sample_comm (X := Bits n) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa
    rw [sample_comm (X := Seed m t) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π
    rw [sample_comm (X := Seed m ℓ) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ
    rw [sample_comm (X := TestSet m k) (Y := Bits n)]
  rw [sample_comm (X := Bits n) (Y := Bits n)]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun y => ?_)
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa
    rw [sample_comm (X := Seed m t) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π
    rw [sample_comm (X := Seed m ℓ) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ
    rw [sample_comm (X := TestSet m k) (Y := Bits n)]
  rw [sample_comm (X := Bits n) (Y := Bits n)]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ' => ?_)
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π; arg 2; ext pa
    rw [sample_comm (X := Seed m t) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ; arg 2; ext π
    rw [sample_comm (X := Seed m ℓ) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext θ
    rw [sample_comm (X := TestSet m k) (Y := Bits n)]
  rw [sample_comm (X := Bits n) (Y := Bits n)]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ =>
      congrArg (ACLang.sample (C := QSys) (TestSet m k)) (funext fun π =>
        congrArg (ACLang.sample (C := QSys) (Seed m ℓ)) (funext fun pa =>
          congrArg (ACLang.sample (C := QSys) (Seed m t)) (funext fun au => by
            post_qroute)))))

set_option maxHeartbeats 1200000 in
/-- Step simulation for Alice's ports (`A.Start`, `A.Get`). -/
private theorem realSim_port_A (n m k ℓ t : ℕ)
    (a : (KeyA ℓ).Port) (q : (PostI n m k ℓ t).Q (.inl (.inl a)))
    (s : RunState n m k ℓ t) (hs : runInv s) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl a))
    letI := (PostI n m k ℓ t).canA (.inl (.inl a))
    ((MDIRunBoth .real n m k ℓ t).handle (.inl (.inl a)) q s).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inl (.inl a))) ⊗ₘ
        mapRunToReal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inl (.inl a))) ⊗ₘ mapRunToReal n m k ℓ t s) ≫
      (realSys n m k ℓ t).stepM (.inl (.inl a)) := by
  let _ := (PostI n m k ℓ t).canQ (.inl (.inl a))
  let _ := (PostI n m k ℓ t).canA (.inl (.inl a))
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsA, hmsS, hbaM, hanA, hanB, habAn, hjdM, hjdAb, hvbJ⟩
  cases a
  · -- `A.Start`
    cases q
    cases measured
    · rw [mapRunToReal_rhs_unmeas _ _ rfl]
      dsimp only [MDIRunBoth, runBothHandle]
      simp only [HProg.eval_pure, mapRunToReal, Bool.false_eq_true, ↓reduceIte]
      rw [tensor_writeQ_measOrSample2]
      cases aliceSent <;>
        (refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_);
         refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inl .Start)) _ _ _).symm;
         dsimp_real;
         eval_real [mkRealState, post.alice.handle_A_Start.eq_def, MDI_MEAS.handle_A_Prepare.eq_def, Bool.false_eq_true, ↓reduceIte];
         simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl)
    · rw [mapRunToReal_rhs_meas _ _ rfl]
      refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inl .Start)) _ _ _).symm
      dsimp_real
      simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte]
      cases aliceSent <;>
        (eval_real [mkRealState, post.alice.handle_A_Start.eq_def, MDI_MEAS.handle_A_Prepare.eq_def, Bool.false_eq_true, ↓reduceIte];
         simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)
  · -- `A.Get`
    cases q
    cases measured
    · have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
      subst hba0
      rw [mapRunToReal_rhs_unmeas _ _ rfl]
      dsimp only [MDIRunBoth, runBothHandle]
      simp only [Bool.and_false, ↓reduceIte, HProg.eval_pure, mapRunToReal, Bool.false_eq_true]
      rw [tensor_writeQ_measOrSample2]
      cases aliceSent <;>
        (refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_);
         refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inl .Get)) _ _ _).symm;
         dsimp_real;
         eval_real [mkRealState, post.alice.handle_A_Get.eq_def, AUTH1.handler.eq_def, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte];
         simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl)
    · rw [mapRunToReal_rhs_meas _ _ rfl]
      refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inl .Get)) _ _ _).symm
      dsimp_real
      cases aliceSent
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        eval_real [mkRealState, post.alice.handle_A_Get.eq_def, AUTH1.handler.eq_def, AUTH1_BA.handler.eq_def]
        simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl
      · cases baDelivered
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
          eval_real [mkRealState, post.alice.handle_A_Get.eq_def, AUTH1.handler.eq_def, AUTH1_BA.handler.eq_def]
          simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl
        · cases vbDelivered
          · cases answered <;>
              (simp only [Bool.and_true, ↓reduceIte, HProg.eval_pure, mapRunToReal];
               eval_real [mkRealState, post.alice.handle_A_Get.eq_def, AUTH1.handler.eq_def,
                 AUTH1_BA.handler.eq_def, RunState.aKey, RunState.msg];
               simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)
          · have hjd : judged = true := hjdM rfl
            have hab : abDelivered = true := (habAn hjd).2
            have han : answered = true := hanB hab
            subst hjd; subst hab; subst han
            simp only [Bool.and_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
            eval_real [mkRealState, post.alice.handle_A_Get.eq_def, AUTH1.handler.eq_def,
              AUTH1_BA.handler.eq_def, RunState.aKey, RunState.pass, RunState.finish, RunState.msg]
            generalize (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = ok
            cases ok <;> (eval_real [Bool.true_and, Bool.false_eq_true, ↓reduceIte]; simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)

set_option maxHeartbeats 1200000 in
/-- Step simulation for Bob's ports (`B.Start`, `B.Get`). -/
private theorem realSim_port_B (n m k ℓ t : ℕ)
    (b : (KeyB ℓ).Port) (q : (PostI n m k ℓ t).Q (.inl (.inr b)))
    (s : RunState n m k ℓ t) (hs : runInv s) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr b))
    letI := (PostI n m k ℓ t).canA (.inl (.inr b))
    ((MDIRunBoth .real n m k ℓ t).handle (.inl (.inr b)) q s).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inl (.inr b))) ⊗ₘ
        mapRunToReal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inl (.inr b))) ⊗ₘ mapRunToReal n m k ℓ t s) ≫
      (realSys n m k ℓ t).stepM (.inl (.inr b)) := by
  let _ := (PostI n m k ℓ t).canQ (.inl (.inr b))
  let _ := (PostI n m k ℓ t).canA (.inl (.inr b))
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsA, hmsS, hbaM, hanA, hanB, habAn, hjdM, hjdAb, hvbJ⟩
  cases b
  · -- `B.Start`
    cases q
    cases measured
    · rw [mapRunToReal_rhs_unmeas _ _ rfl]
      by_cases hHon : passArmed && announced.isNone && (!sentB || !takenB)
      · -- Honest Bell-state measurement branch (`honest_mdi_bell_equiv`)
        have hpa : passArmed = true := by cases passArmed; simp at hHon; rfl
        have hann : announced = none := by cases announced; rfl; simp [hpa] at hHon
        have hal : aliceSent = true := hpA hpa
        have hta0 : takenA = false := by
          have h := hpAt hpa (by simp [hann]); cases takenA; rfl; cases h
        have htb0 : takenB = false := by
          cases sentB
          · cases takenB; rfl; cases htB rfl
          · simp [hpa, hann] at hHon; exact hHon
        subst hpa; subst hann; subst hal; subst hta0; subst htb0
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.not_false, Bool.or_true, Bool.and_true, Option.isNone_none, ↓reduceIte,
          HProg.eval_draw, HProg.eval_map, HProg.eval_meas, HProg.eval_pure, mapRunToReal,
          measOrSample2, measOrSample1, Bool.false_eq_true, prepHonestQ, eprMeasAQ, eprMeasBQ,
          eprResetQ]
        let kOut : Bits n → Bits n → (Bits n × Bits n) →
            (𝟙_ QSys ⟶ AC.reg QSys Unit ⊗ (AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q)) :=
          fun x₀ y₀ ba =>
            (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) () ((PostI n m k ℓ t).qOut (.inl (.inr .Start))) ⊗ₘ
              (realUnit n m k ℓ t ≫ writeP (C := QSys)
                (mkRealState
                  { x := x₀, θ, π, pa, au, θ', y := y₀, kIdeal,
                    aliceSent := true, sentB := true, takenA := true, takenB := true,
                    passArmed := true, announced := some ba, measured := true,
                    baDelivered, answered, abDelivered, judged, vbDelivered } x₀ y₀)
                (realSys n m k ℓ t).Q))
        have hbell := honest_mdi_bell_equiv (n := n) θ θ' kOut
        trans ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) ≫
            ACLang.sample (C := QSys) (Bits n × Bits n) (fun ba =>
              eprN n ≫
                AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
                  ((measBB84 θ ▷ Qubits n) ≫ (λ_ _).inv)
                  (fun x₀ => (λ_ (Qubits n)).hom ≫
                    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                      (measBB84 θ' ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
                      (fun y₀ => (λ_ (𝟙_ QSys)).hom ≫ kOut x₀ y₀ ba))))
        · rw [comp_sample_hom, comp_sample_hom]
          refine congrArg (ACLang.sample (C := QSys) (Bits n × Bits n)) (funext fun ba => ?_)
          simp only [← Category.assoc]
          rw [AC.Register.comp_case, AC.Register.comp_case]
          refine congrArg₂ (AC.Register.case (L := 𝟙_ QSys) (R := Qubits n))
            (by qroute) (funext fun x₀ => ?_)
          simp only [Category.assoc]
          rw [AC.Register.comp_case]
          refine congrArg₂ (AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := 𝟙_ QSys))
            (by qroute) (funext fun y₀ => ?_)
          simp only [kOut]; post_qroute
        · rw [hbell]
          have hdisc : (λ_ (Qubits n ⊗ Qubits n)).hom ≫ AC.Affine.discard (Qubits n ⊗ Qubits n) =
              (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
                (λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) :=
            (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
          rw [← Category.assoc ((λ_ _).hom), hdisc, Category.assoc, Category.assoc, Category.assoc,
            comp_sample_hom]
          refine congrArg _ (congrArg _ (congrArg _ ?_))
          refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x₀ => ?_)
          refine congrArg _ ?_
          refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun y₀ => ?_)
          refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inr .Start)) _ _ _).symm
          dsimp_real
          cases sentB
          · eval_real [mkRealState, post.bob.handle_B_Start.eq_def,
              MDI_MEAS.handle_B_Prepare.eq_def, AUTH1_BA.handler.eq_def, kOut, mdiFlip_mdiFlip]
            simp only [← Category.assoc, AC.Register.comp_case]
            apply case_eq_of_isos
            · simp only [IsUnitObj.iso, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom]
              post_qroute
            · intro ba
              have hjd0 : judged = false := by cases judged; rfl; cases (habAn rfl).1
              rw [show (writeQ (C := QSys) () none ⊗ₘ (realUnit n m k ℓ t ≫ writeP (C := QSys) _ (realSys n m k ℓ t).Q)) =
                  (𝟙 (𝟙_ QSys) ⊗ₘ realUnit n m k ℓ t) ≫
                  (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) _ (realSys n m k ℓ t).Q) from by
                rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]]
              simp only [← Category.assoc]
              symm; apply eq_of_realQ_prefix; rfl; simp [hjd0]
          · eval_real [mkRealState, post.bob.handle_B_Start.eq_def,
              MDI_MEAS.handle_B_Poll.eq_def, AUTH1_BA.handler.eq_def, kOut, mdiFlip_mdiFlip]
            simp only [← Category.assoc, AC.Register.comp_case]
            apply case_eq_of_isos
            · simp only [IsUnitObj.iso, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom]
              post_qroute
            · intro ba
              have hjd0 : judged = false := by cases judged; rfl; cases (habAn rfl).1
              rw [show (writeQ (C := QSys) () none ⊗ₘ (realUnit n m k ℓ t ≫ writeP (C := QSys) _ (realSys n m k ℓ t).Q)) =
                  (𝟙 (𝟙_ QSys) ⊗ₘ realUnit n m k ℓ t) ≫
                  (writeQ (C := QSys) () none ⊗ₘ writeP (C := QSys) _ (realSys n m k ℓ t).Q) from by
                rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]]
              simp only [← Category.assoc]
              symm; apply eq_of_realQ_prefix; rfl; simp [hjd0]
      · -- Adversarial or not-yet-announced branch
        cases announced
        · -- `announced = none`: just set `sentB := true`
          dsimp only [MDIRunBoth, runBothHandle]
          simp only [Bool.not_false, ↓reduceIte, hHon, HProg.eval_pure, mapRunToReal,
            Bool.false_eq_true]
          rw [tensor_writeQ_measOrSample2]
          refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
          refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inr .Start)) _ _ _).symm
          dsimp_real
          cases sentB
          · cases passArmed
            · eval_real [mkRealState, post.bob.handle_B_Start.eq_def, MDI_MEAS.handle_B_Prepare.eq_def]
              simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
            · exfalso; simp at hHon
          · cases passArmed <;> cases takenB <;>
              (try (exfalso; simp at hHon; done)) <;>
              (eval_real [mkRealState, post.bob.handle_B_Start.eq_def, MDI_MEAS.handle_B_Poll.eq_def];
               simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl)
        · -- `announced = some (b, a)`: `prepAdvQ_measOrSample2`!
          rename_i ba; rcases ba with ⟨b, a⟩
          have hjd0 : judged = false := by cases judged; rfl; cases (habAn rfl).1
          dsimp only [MDIRunBoth, runBothHandle]
          simp only [Bool.not_false, Option.isNone_some, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_meas, HProg.eval_pure,
            mapRunToReal]
          let kAdv : Bits n → Bits n →
              (𝟙_ QSys ⟶ AC.reg QSys Unit ⊗ (AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q)) :=
            fun x' y' =>
              (λ_ (𝟙_ QSys)).inv ≫ (writeQ (C := QSys) () ((PostI n m k ℓ t).qOut (.inl (.inr .Start))) ⊗ₘ
                (realUnit n m k ℓ t ≫ writeP (C := QSys)
                  (mkRealState
                    { x := x', θ, π, pa, au, θ', y := y', kIdeal,
                      aliceSent, sentB := true, takenA, takenB,
                      passArmed, announced := some (b, a), measured := true,
                      baDelivered, answered, abDelivered, judged, vbDelivered } x' y')
                  (realSys n m k ℓ t).Q))
          have hadv := prepAdvQ_measOrSample2 (n := n) takenA takenB θ θ' b a kAdv
          trans (prepAdvQ n takenA takenB b a ≫
              AC.Register.case (L := 𝟙_ QSys) (R := Qubits n) (eprMeasAQ θ)
                (fun x' => (λ_ (Qubits n)).hom ≫
                  AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
                    ((λ_ (Qubits n)).inv ≫ eprMeasBQ θ')
                    (fun y' => (λ_ (𝟙_ QSys)).hom ≫ kAdv x' y')))
          · refine congrArg _ (congrArg (AC.Register.case _) (funext fun x' => ?_))
            rw [AC.Register.comp_case]
            refine congrArg₂ (AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := 𝟙_ QSys))
              (by qroute) (funext fun y' => ?_)
            simp only [kAdv, eprResetQ]; post_qroute
          · rw [hadv]
            refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
            refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inr .Start)) _ _ _).symm
            dsimp_real
            cases sentB
            · eval_real [mkRealState, post.bob.handle_B_Start.eq_def,
                MDI_MEAS.handle_B_Prepare.eq_def, AUTH1_BA.handler.eq_def, kAdv, mdiFlip_mdiFlip]
              simp only [← Category.assoc]; apply eq_unmeas_any; rfl; simp [hjd0]
            · eval_real [mkRealState, post.bob.handle_B_Start.eq_def,
                MDI_MEAS.handle_B_Poll.eq_def, AUTH1_BA.handler.eq_def, kAdv, mdiFlip_mdiFlip]
              simp only [← Category.assoc]; apply eq_unmeas_any; rfl; simp [hjd0]
    · -- `measured = true`: no-op!
      rw [mapRunToReal_rhs_meas _ _ rfl]
      refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inr .Start)) _ _ _).symm
      dsimp_real
      simp only [mapRunToReal]
      eval_real [mkRealState, post.bob.handle_B_Start.eq_def]
      simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl
  · -- `B.Get`
    cases q
    cases measured
    · rw [mapRunToReal_rhs_unmeas _ _ rfl]
      dsimp only [MDIRunBoth, runBothHandle]
      simp only [Bool.false_and, ↓reduceIte, HProg.eval_pure, mapRunToReal, Bool.false_eq_true]
      rw [tensor_writeQ_measOrSample2]
      refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
      refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inr .Get)) _ _ _).symm
      dsimp_real
      eval_real [mkRealState, post.bob.handle_B_Get.eq_def]
      simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
    · rw [mapRunToReal_rhs_meas _ _ rfl]
      refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inl (.inr .Get)) _ _ _).symm
      dsimp_real
      cases abDelivered
      · simp only [mapRunToReal]
        eval_real [mkRealState, post.bob.handle_B_Get.eq_def, AUTH1.handler.eq_def, AUTH1_BA.handler.eq_def]
        simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl
      · have han1 : answered = true := hanB rfl
        subst han1
        cases judged <;>
          (simp only [mapRunToReal];
           eval_real [mkRealState, post.bob.handle_B_Get.eq_def, AUTH1.handler.eq_def,
             AUTH1_BA.handler.eq_def, RunState.bKey, RunState.pass, RunState.finish, RunState.msg];
           simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)

set_option maxHeartbeats 800000 in
/-- Step simulation for Eve's `MDI_MEAS.E` ports (`TakeA`, `TakeB`, `Announce`, `Pass`). -/
private theorem realSim_port_EM (n m k ℓ t : ℕ)
    (e : (MDI_MEAS.E n).Port) (q : (PostI n m k ℓ t).Q (.inr (.inl e)))
    (s : RunState n m k ℓ t) (hs : runInv s) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl e))
    letI := (PostI n m k ℓ t).canA (.inr (.inl e))
    ((MDIRunBoth .real n m k ℓ t).handle (.inr (.inl e)) q s).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inr (.inl e))) ⊗ₘ
        mapRunToReal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inr (.inl e))) ⊗ₘ mapRunToReal n m k ℓ t s) ≫
      (realSys n m k ℓ t).stepM (.inr (.inl e)) := by
  let _ := (PostI n m k ℓ t).canQ (.inr (.inl e))
  let _ := (PostI n m k ℓ t).canA (.inr (.inl e))
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsA, hmsS, hbaM, hanA, hanB, habAn, hjdM, hjdAb, hvbJ⟩
  cases e
  · -- `TakeA`
      cases q
      by_cases hT : aliceSent && !takenA && !passArmed && announced.isNone
      · have hal : aliceSent = true := by cases aliceSent; simp at hT; rfl
        have hta0 : takenA = false := by cases takenA; rfl; simp [hal] at hT
        have hpa0 : passArmed = false := by cases passArmed; rfl; simp [hal, hta0] at hT
        have hann : announced = none := by cases announced; rfl; simp [hal, hta0, hpa0] at hT
        have hms0 : measured = false := by cases measured; rfl; cases hann ▸ hmsS rfl
        subst hal; subst hta0; subst hpa0; subst hann; subst hms0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.not_false, Bool.and_true, Option.isNone_none, ↓reduceIte,
          HProg.eval_map, HProg.eval_pure, mapRunToReal, Bool.false_eq_true]
        let kT : Bits n → Bits n →
            (𝟙_ QSys ⟶ AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q) :=
          fun x₀ y₀ => realUnit n m k ℓ t ≫ writeP (C := QSys)
            (mkRealState
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent := true, sentB, takenA := true, takenB,
                passArmed := false, announced := none, measured := false,
                baDelivered, answered, abDelivered, judged, vbDelivered } x₀ y₀)
            (realSys n m k ℓ t).Q
        have htk := takeAQ_measOrSample2 (n := n) takenB θ θ' kT
        have hwrap : takeAQ n ≫ (writeQ (C := QSys) true (some (Qubits n)) ⊗ₘ measOrSample2 true takenB θ θ' kT) =
            (takeAQ n ≫ (Qubits n ◁ measOrSample2 true takenB θ θ' kT)) ≫
              (writeQ (C := QSys) true (some (Qubits n)) ▷ _) := by
          rw [Category.assoc, MonoidalCategory.tensorHom_def']
        rw [hwrap, htk, Category.assoc, ← measOrSample2_comp]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .TakeA)) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, MDI_MEAS.handle_E_TakeA.eq_def, kT, Bool.false_eq_true, ↓reduceIte]
        post_qroute
      · cases measured
        · rw [mapRunToReal_rhs_unmeas _ _ rfl]
          dsimp only [MDIRunBoth, runBothHandle]
          simp only [hT, ↓reduceIte, HProg.eval_map, HProg.eval_pure, mapRunToReal,
            Bool.false_eq_true, takeNothingQ]
          let s0 : RunState n m k ℓ t :=
            { x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
              announced, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered }
          have hwrap : (vacuum n ▷ (Qubits n ⊗ Qubits n)) ≫
              (writeQ (C := QSys) false (some (Qubits n)) ⊗ₘ measOrSample2 takenA takenB θ θ'
                (fun x₀ y₀ => realUnit n m k ℓ t ≫ writeP (C := QSys) (mkRealState s0 x₀ y₀) (realSys n m k ℓ t).Q)) =
              (λ_ (Qubits n ⊗ Qubits n)).hom ≫
                measOrSample2 takenA takenB θ θ' (fun x₀ y₀ =>
                  (λ_ (𝟙_ QSys)).inv ≫ ((vacuum n ≫ writeQ (C := QSys) false (some (Qubits n))) ⊗ₘ
                    (realUnit n m k ℓ t ≫ writeP (C := QSys) (mkRealState s0 x₀ y₀) (realSys n m k ℓ t).Q))) := by
            rw [measOrSample2_pull_unit_left, ← Category.assoc, ← Category.assoc]
            rw [MonoidalCategory.tensorHom_def', ← Category.assoc]
            qroute
          rw [hwrap]
          refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
          refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .TakeA)) _ _ _).symm
          dsimp only [s0]
          dsimp_real
          cases aliceSent <;> cases takenA <;> cases passArmed <;> cases announced <;>
            (try (exfalso; simp at hT; done)) <;>
            (eval_real [mkRealState, MDI_MEAS.handle_E_TakeA.eq_def]; post_qroute)
        · have hann : announced.isSome = true := hmsS rfl
          cases announced
          · cases hann
          · rw [mapRunToReal_rhs_meas _ _ rfl]
            refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .TakeA)) _ _ _).symm
            dsimp_real
            simp only [Option.isNone_some, Bool.and_false, HProg.eval_map, mapRunToReal, takeNothingQ]
            eval_real [mkRealState, MDI_MEAS.handle_E_TakeA.eq_def, Bool.false_eq_true, ↓reduceIte]
            post_qroute
  · -- `TakeB`
      cases q
      by_cases hT : sentB && !takenB && announced.isNone
      · have hsb : sentB = true := by cases sentB; simp at hT; rfl
        have htb0 : takenB = false := by cases takenB; rfl; simp [hsb] at hT
        have hann : announced = none := by cases announced; rfl; simp [hsb, htb0] at hT
        have hms0 : measured = false := by cases measured; rfl; cases hann ▸ hmsS rfl
        subst hsb; subst htb0; subst hann; subst hms0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.not_false, Bool.and_true, Option.isNone_none, ↓reduceIte,
          HProg.eval_map, HProg.eval_pure, mapRunToReal, Bool.false_eq_true]
        let kT : Bits n → Bits n →
            (𝟙_ QSys ⟶ AC.reg QSys (realSys n m k ℓ t).S ⊗ (realSys n m k ℓ t).Q) :=
          fun x₀ y₀ => realUnit n m k ℓ t ≫ writeP (C := QSys)
            (mkRealState
              { x, θ, π, pa, au, θ', y, kIdeal,
                aliceSent, sentB := true, takenA, takenB := true,
                passArmed, announced := none, measured := false,
                baDelivered, answered, abDelivered, judged, vbDelivered } x₀ y₀)
            (realSys n m k ℓ t).Q
        have htk := takeBQ_measOrSample2 (n := n) takenA θ θ' kT
        have hwrap : takeBQ n ≫ (writeQ (C := QSys) true (some (Qubits n)) ⊗ₘ measOrSample2 takenA true θ θ' kT) =
            (takeBQ n ≫ (Qubits n ◁ measOrSample2 takenA true θ θ' kT)) ≫
              (writeQ (C := QSys) true (some (Qubits n)) ▷ _) := by
          rw [Category.assoc, MonoidalCategory.tensorHom_def']
        rw [hwrap, htk, Category.assoc, ← measOrSample2_comp]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .TakeB)) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, MDI_MEAS.handle_E_TakeB.eq_def, kT, Bool.false_eq_true, ↓reduceIte]
        post_qroute
      · cases measured
        · rw [mapRunToReal_rhs_unmeas _ _ rfl]
          dsimp only [MDIRunBoth, runBothHandle]
          simp only [hT, ↓reduceIte, HProg.eval_map, HProg.eval_pure, mapRunToReal,
            Bool.false_eq_true, takeNothingQ]
          let s0 : RunState n m k ℓ t :=
            { x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
              announced, measured := false, baDelivered, answered, abDelivered, judged, vbDelivered }
          have hwrap : (vacuum n ▷ (Qubits n ⊗ Qubits n)) ≫
              (writeQ (C := QSys) false (some (Qubits n)) ⊗ₘ measOrSample2 takenA takenB θ θ'
                (fun x₀ y₀ => realUnit n m k ℓ t ≫ writeP (C := QSys) (mkRealState s0 x₀ y₀) (realSys n m k ℓ t).Q)) =
              (λ_ (Qubits n ⊗ Qubits n)).hom ≫
                measOrSample2 takenA takenB θ θ' (fun x₀ y₀ =>
                  (λ_ (𝟙_ QSys)).inv ≫ ((vacuum n ≫ writeQ (C := QSys) false (some (Qubits n))) ⊗ₘ
                    (realUnit n m k ℓ t ≫ writeP (C := QSys) (mkRealState s0 x₀ y₀) (realSys n m k ℓ t).Q))) := by
            rw [measOrSample2_pull_unit_left, ← Category.assoc, ← Category.assoc]
            rw [MonoidalCategory.tensorHom_def', ← Category.assoc]
            qroute
          rw [hwrap]
          refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
          refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .TakeB)) _ _ _).symm
          dsimp only [s0]
          dsimp_real
          cases sentB <;> cases takenB <;> cases announced <;>
            (try (exfalso; simp at hT; done)) <;>
            (eval_real [mkRealState, MDI_MEAS.handle_E_TakeB.eq_def]; post_qroute)
        · have hann : announced.isSome = true := hmsS rfl
          cases announced
          · cases hann
          · rw [mapRunToReal_rhs_meas _ _ rfl]
            refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .TakeB)) _ _ _).symm
            dsimp_real
            simp only [Option.isNone_some, Bool.and_false, HProg.eval_map, mapRunToReal, takeNothingQ]
            eval_real [mkRealState, MDI_MEAS.handle_E_TakeB.eq_def, Bool.false_eq_true, ↓reduceIte]
            post_qroute
  · -- `Announce`
      cases measured
      · rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        cases announced <;> cases passArmed <;>
          (simp only [Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true,
             Bool.true_and, Bool.false_and, Bool.and_false, ↓reduceIte, HProg.eval_pure,
             mapRunToReal, Bool.false_eq_true];
           rw [tensor_writeQ_measOrSample2];
           refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_);
           refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .Announce)) _ _ _).symm;
           dsimp_real;
           eval_real [mkRealState, MDI_MEAS.handle_E_Announce.eq_def];
           simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl)
      · have hann : announced.isSome = true := hmsS rfl
        cases announced
        · cases hann
        · rw [mapRunToReal_rhs_meas _ _ rfl]
          refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .Announce)) _ _ _).symm
          dsimp_real
          simp only [Option.isNone_some, Bool.false_and, mapRunToReal]
          eval_real [mkRealState, MDI_MEAS.handle_E_Announce.eq_def]
          simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl
  · -- `Pass`
      cases q
      cases measured
      · rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        cases aliceSent <;> cases takenA <;> cases passArmed <;> cases announced <;>
          (simp only [Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true,
             Bool.and_false, Bool.and_true, ↓reduceIte,
             HProg.eval_pure, mapRunToReal, Bool.false_eq_true];
           rw [tensor_writeQ_measOrSample2];
           refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_);
           refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .Pass)) _ _ _).symm;
           dsimp_real;
           eval_real [mkRealState, MDI_MEAS.handle_E_Pass.eq_def];
           simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl)
      · have hann : announced.isSome = true := hmsS rfl
        cases announced
        · cases hann
        · rw [mapRunToReal_rhs_meas _ _ rfl]
          refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inl .Pass)) _ _ _).symm
          dsimp_real
          simp only [Option.isNone_some, Bool.and_false, mapRunToReal]
          eval_real [mkRealState, MDI_MEAS.handle_E_Pass.eq_def]
          simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl

set_option maxHeartbeats 800000 in
/-- Step simulation for Eve's authenticated-channel ports (`ab`, `ba`, `vb`). -/
private theorem realSim_port_EAuth (n m k ℓ t : ℕ)
    (e : ((QIface.ofCIface (AUTH1.E (C := QSys) (AliceMsg n m k ℓ t))).sum
      ((QIface.ofCIface (AUTH1_BA.E (C := QSys) (BobMsg n))).sum
        (QIface.ofCIface (AUTH1_BA.E (C := QSys) Bool)))).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr e)))
    (s : RunState n m k ℓ t) (hs : runInv s) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr e))
    letI := (PostI n m k ℓ t).canA (.inr (.inr e))
    ((MDIRunBoth .real n m k ℓ t).handle (.inr (.inr e)) q s).eval
      (fun r => writeQ (C := QSys) r.1 ((PostI n m k ℓ t).qOut (.inr (.inr e))) ⊗ₘ
        mapRunToReal n m k ℓ t r.2) =
    (writeQ (C := QSys) q ((PostI n m k ℓ t).qIn (.inr (.inr e))) ⊗ₘ mapRunToReal n m k ℓ t s) ≫
      (realSys n m k ℓ t).stepM (.inr (.inr e)) := by
  let _ := (PostI n m k ℓ t).canQ (.inr (.inr e))
  let _ := (PostI n m k ℓ t).canA (.inr (.inr e))
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aliceSent, sentB, takenA, takenB, passArmed,
    announced, measured, baDelivered, answered, abDelivered, judged, vbDelivered⟩
  dsimp only [runInv] at hs
  rcases hs with ⟨htA, htB, hpA, hpAt, hmsA, hmsS, hbaM, hanA, hanB, habAn, hjdM, hjdAb, hvbJ⟩
  rcases e with e | e | e
  · -- `ab.{Read, Deliver}`
    cases e <;> cases q
    · cases measured
      · have han0 : answered = false := by cases answered; rfl; cases hbaM (hanA rfl).2
        subst han0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inl .Read))) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, AUTH1.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
      · rw [mapRunToReal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inl .Read))) _ _ _).symm
        dsimp_real
        cases answered <;>
          (simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte];
           eval_real [mkRealState, AUTH1.handler.eq_def, RunState.msg, Bool.false_eq_true, ↓reduceIte];
           simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)
    · cases measured
      · have han0 : answered = false := by cases answered; rfl; cases hbaM (hanA rfl).2
        have hab0 : abDelivered = false := by cases abDelivered; rfl; cases han0 ▸ hanB rfl
        subst han0; subst hab0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inl .Deliver))) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, AUTH1.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
      · rw [mapRunToReal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inl .Deliver))) _ _ _).symm
        dsimp_real
        cases answered <;> cases abDelivered <;>
          (simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte];
           eval_real [mkRealState, AUTH1.handler.eq_def, Bool.false_eq_true, ↓reduceIte];
           simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)
  · -- `ba.{Read, Deliver}`
    cases e <;> cases q
    · cases measured
      · rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inl .Read)))) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
      · rw [mapRunToReal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inl .Read)))) _ _ _).symm
        dsimp_real
        simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte]
        eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl
    · cases measured
      · have hba0 : baDelivered = false := by cases baDelivered; rfl; cases hbaM rfl
        subst hba0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inl .Deliver)))) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
      · rw [mapRunToReal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inl .Deliver)))) _ _ _).symm
        dsimp_real
        cases baDelivered <;>
          (simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte];
           eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte];
           simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)
  · -- `vb.{Read, Deliver}`
    cases e <;> cases q
    · cases measured
      · have hjd0 : judged = false := by cases judged; rfl; cases (habAn rfl).1
        subst hjd0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inr .Read)))) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
      · rw [mapRunToReal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inr .Read)))) _ _ _).symm
        dsimp_real
        cases judged <;>
          (simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte];
           eval_real [mkRealState, AUTH1_BA.handler.eq_def, RunState.pass, RunState.finish, RunState.msg, Bool.false_eq_true, ↓reduceIte];
           simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)
    · cases measured
      · have hjd0 : judged = false := by cases judged; rfl; cases (habAn rfl).1
        have hvb0 : vbDelivered = false := by cases vbDelivered; rfl; cases hjd0 ▸ hjdM rfl
        subst hjd0; subst hvb0
        rw [mapRunToReal_rhs_unmeas _ _ rfl]
        dsimp only [MDIRunBoth, runBothHandle]
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapRunToReal]
        rw [tensor_writeQ_measOrSample2]
        refine congrArg _ (measOrSample2_congr _ _ _ _ fun x₀ y₀ => ?_)
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inr .Deliver)))) _ _ _).symm
        dsimp_real
        eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte]
        simp only [← Category.assoc]; apply eq_unmeas_any; rfl; rfl
      · rw [mapRunToReal_rhs_meas _ _ rfl]
        refine Eq.trans ?_ (apply_step_written (realSys n m k ℓ t) (.inr (.inr (.inr (.inr .Deliver)))) _ _ _).symm
        dsimp_real
        cases judged <;> cases vbDelivered <;>
          (simp only [HProg.eval_pure, mapRunToReal, ↓reduceIte];
           eval_real [mkRealState, AUTH1_BA.handler.eq_def, Bool.false_eq_true, ↓reduceIte];
           simp only [← Category.assoc]; apply eq_meas_any; rfl; rfl)

/-- Exact `0`-error simulation `MDIRunBoth .real ⟶ realSys`. -/
def realSimHomOn (n m k ℓ t : ℕ) :
    AC.Resource.HomOn (MDIRunBoth .real n m k ℓ t).res (realSys n m k ℓ t).res :=
  HSystem.hom_of_inv_both (MDIRunBoth .real n m k ℓ t) (realSys n m k ℓ t) runInv
    { x := zeroBits n, θ := zeroBits n, π := Classical.ofNonempty,
      pa := Classical.ofNonempty, au := Classical.ofNonempty, θ' := zeroBits n,
      y := zeroBits n, kIdeal := zeroBits ℓ,
      aliceSent := false, sentB := false, takenA := false, takenB := false,
      passArmed := false, announced := none, measured := false,
      baDelivered := false, answered := false, abDelivered := false,
      judged := false, vbDelivered := false }
    (by simp [runInv]) (mapRunToReal n m k ℓ t)
    (by dsimp only [MDIRunBoth, runInit]; hprog_simp [runInv]; simp)
    (realSim_init n m k ℓ t)
    (fun j q s hs => ⟨runInv_step .real n m k ℓ t j q s hs, by
      rcases j with (a | b) | (e | e)
      · exact realSim_port_A n m k ℓ t a q s hs
      · exact realSim_port_B n m k ℓ t b q s hs
      · exact realSim_port_EM n m k ℓ t e q s hs
      · exact realSim_port_EAuth n m k ℓ t e q s hs⟩)

/-- **Stage S1a**: exact observation equality between the real world of `post` and
`MDIRunBoth .real`. -/
theorem obs_real_eq_both (n m k ℓ t : ℕ)
    (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    AC.obs (((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp D) =
      (AC.attach D ((MDIRunBoth .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
  rw [AC.obs_comp, AC.toRes_comp]
  let hSim := (realSimHomOn n m k ℓ t).restrict (postRel n m k ℓ t)
  exact ((realFusedHom n m k ℓ t).under D).obs_eq.symm.trans
    ((hSim.normalHom.under D).obs_eq.symm.trans (hSim.normalSelf.under D).obs_eq)

end

end ACMDIQKD.PostRun
