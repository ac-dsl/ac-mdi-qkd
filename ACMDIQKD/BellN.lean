/-
# `n`-qubit Bell-basis measurement, bitwise Pauli, and MDI-QKD entanglement swapping (`ACMDIQKD.BellN`)

Provides the quantum primitives needed for Measurement-Device-Independent QKD (Lo–Curty–Qi 2012):

* `pauliN b a : Qubits n ⟶ Qubits n`: bitwise Pauli `X^{b_i} Z^{a_i}` (unitary, involutive as a CPTP map).
* `mdiCorr θ b a` / `mdiFlip y θ b a`: Bob's classical Bell-outcome bit-flip correction
  `y_i ⊕ (if θ_i then a_i else b_i)`.
* `pauliN_measBB84_case`: applying `pauliN b a` before `measBB84 θ` is identically equal to
  measuring `measBB84 θ` and flipping the classical outcome by `mdiCorr θ b a`.
* `bellMeasN n : Qubits n ⊗ Qubits n ⟶ AC.reg QSys (Bits n × Bits n)`: `n`-fold Bell-basis
  measurement (`|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩`).
* `eprN_eprN_bellMeasN_case`: **Entanglement Swapping** — preparing two copies of `eprN n`
  (`(A, A')` and `(B, B')`) and performing `bellMeasN n` on `(A', B')` produces a uniformly random
  `(b, a) : Bits n × Bits n` while projecting `(A, B)` onto `(Qubits n ◁ pauliN b a)` applied to `eprN n`.
-/
import ACLang
import ACQuantum

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

noncomputable section

namespace ACMDIQKD

/-! ## Classical Bell-outcome correction -/

/-- Classical bit-flip mask for Bob given his basis `θ` and Charlie's Bell outcome `(b, a)`:
in the `Z` basis (`θ i = false`) flip by `b i`; in the `X` basis (`θ i = true`) flip by `a i`. -/
def mdiCorr {n : ℕ} (θ b a : Bits n) : Bits n :=
  fun i => if θ i then a i else b i

/-- Bob's Bell-corrected raw bits `y_i ⊕ mdiCorr θ b a i`. -/
def mdiFlip {n : ℕ} (y θ b a : Bits n) : Bits n :=
  fun i => xor (y i) (mdiCorr θ b a i)

@[simp] theorem mdiFlip_mdiFlip {n : ℕ} (y θ b a : Bits n) :
    mdiFlip (mdiFlip y θ b a) θ b a = y := by
  funext i
  simp only [mdiFlip, mdiCorr]
  cases y i <;> cases θ i <;> cases b i <;> cases a i <;> rfl

/-- `mdiFlip · θ b a` as an involutive equivalence on `Bits n`. -/
def mdiFlipEquiv {n : ℕ} (θ b a : Bits n) : Bits n ≃ Bits n where
  toFun y := mdiFlip y θ b a
  invFun y := mdiFlip y θ b a
  left_inv y := mdiFlip_mdiFlip y θ b a
  right_inv y := mdiFlip_mdiFlip y θ b a

/-! ## Bitwise `n`-qubit Pauli `pauliN b a` -/

/-- Single-qubit Pauli matrix `X^b Z^a` (`|x⟩ ↦ (-1)^{a ∧ x} |x ⊕ b⟩`). -/
def pauli1 (b a : Bool) : Matrix Bool Bool ℂ :=
  fun y x => if y = xor x b then (if a && x then -1 else 1) else 0

private theorem sum_bool {M : Type*} [AddCommMonoid M] (f : Bool → M) :
    ∑ x : Bool, f x = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

theorem pauli1_mul_conjTranspose (b a : Bool) : pauli1 b a * (pauli1 b a)ᴴ = 1 := by
  ext y z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, sum_bool, pauli1]
  cases b <;> cases a <;> cases y <;> cases z <;> simp

theorem pauli1_mul_self (b a : Bool) :
    pauli1 b a * pauli1 b a = (if a && b then (-1 : ℂ) else 1) • (1 : Matrix Bool Bool ℂ) := by
  ext y z
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sum_bool, pauli1]
  cases b <;> cases a <;> cases y <;> cases z <;> simp

/-- `n`-qubit bitwise Pauli matrix `⨂_i (X^{b_i} Z^{a_i})`. -/
def pauliMat {n : ℕ} (b a : Bits n) : Matrix (Bits n) (Bits n) ℂ :=
  fun y x => ∏ i, pauli1 (b i) (a i) (y i) (x i)

theorem pauliMat_mul_conjTranspose_canon {n : ℕ} (b a : Bits n) :
    pauliMat b a * (pauliMat b a)ᴴ = 1 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : Bits n,
      pauliMat b a y x * (pauliMat b a)ᴴ x z =
      ∏ i, (pauli1 (b i) (a i) (y i) (x i) * (pauli1 (b i) (a i))ᴴ (x i) (z i)) := fun x => by
    simp only [pauliMat, Matrix.conjTranspose_apply, star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (xi : Bool) => pauli1 (b i) (a i) (y i) xi * (pauli1 (b i) (a i))ᴴ xi (z i))]
  have h1 : ∀ i, ∑ xi : Bool, pauli1 (b i) (a i) (y i) xi * (pauli1 (b i) (a i))ᴴ xi (z i) =
      if y i = z i then 1 else 0 := fun i => by
    have := congrFun (congrFun (pauli1_mul_conjTranspose (b i) (a i)) (y i)) (z i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [h1]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [ite_eq_right_iff.mpr fun h => (hyz h).elim]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
      by_contra h; exact hyz (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => (hi h).elim)

theorem pauliMat_mul_conjTranspose {n : ℕ} (b a : Bits n) [Fintype (Bits n)] [DecidableEq (Bits n)] :
    pauliMat b a * (pauliMat b a)ᴴ = 1 := by
  convert pauliMat_mul_conjTranspose_canon b a using 2 <;> congr!

/-- `n`-qubit bitwise Pauli unitary. -/
def pauliU {n : ℕ} (b a : Bits n) : 𝐔[Qubits n] :=
  ⟨pauliMat b a, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose]
    exact @pauliMat_mul_conjTranspose n b a (Qubits n).fintype (Qubits n).decEq)⟩

/-- `n`-qubit bitwise Pauli CPTP map `X^b Z^a : Qubits n ⟶ Qubits n`. -/
def pauliN {n : ℕ} (b a : Bits n) : Qubits n ⟶ Qubits n :=
  CPTPMap.ofUnitary (pauliU b a)

theorem mm_pauliN {n : ℕ} (b a : Bits n) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    QSys.mm (pauliN b a) M = (pauliU b a).val * M * (pauliU b a).valᴴ := rfl

theorem pauliN_comp_pauliN {n : ℕ} (b a : Bits n) :
    pauliN b a ≫ pauliN b a = 𝟙 (Qubits n) := by
  apply QSys.hom_ext
  change QSys.mm (pauliN b a ≫ pauliN b a) = QSys.mm (𝟙 (Qubits n))
  refine LinearMap.ext fun M => ?_
  rw [QSys.mm_comp, LinearMap.comp_apply, mm_pauliN, mm_pauliN, QSys.mm_id, LinearMap.id_apply]
  have hsq : (pauliU b a).val * (pauliU b a).val =
      (∏ i, (if a i && b i then (-1 : ℂ) else 1)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    ext y z
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : ∑ x ∈ @Finset.univ (Qubits n).carrier (Qubits n).fintype,
          (pauliU b a).val y x * (pauliU b a).val x z =
        ∑ x ∈ @Finset.univ (Bits n) Pi.instFintype,
          ∏ i, (pauli1 (b i) (a i) (y i) (x i) * pauli1 (b i) (a i) (x i) (z i)) := by
      refine (Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ Pi.instFintype))
        (fun _ _ => rfl)).trans (Finset.sum_congr rfl fun x _ => ?_)
      simp only [pauliU, pauliMat, ← Finset.prod_mul_distrib]
    change (∑ x ∈ @Finset.univ (Qubits n).carrier (Qubits n).fintype,
          (pauliU b a).val y x * (pauliU b a).val x z) = _
    rw [hsum]
    have hps := (Fintype.prod_sum (fun i (xi : Bool) =>
      pauli1 (b i) (a i) (y i) xi * pauli1 (b i) (a i) xi (z i))).symm
    rw [hps]
    have h1 : ∀ i, ∑ xi : Bool, pauli1 (b i) (a i) (y i) xi * pauli1 (b i) (a i) xi (z i) =
        (if a i && b i then (-1 : ℂ) else 1) * (if y i = z i then 1 else 0) := fun i => by
      have := congrFun (congrFun (pauli1_mul_self (b i) (a i)) (y i)) (z i)
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using this
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    by_cases hyz : y = z
    · subst hyz; simp
    · rw [ite_eq_right_iff.mpr fun h => (hyz h).elim]
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
        by_contra h; exact hyz (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => (hi h).elim)
  have hstar : (∏ i, (if a i && b i then (-1 : ℂ) else 1)) *
      star (∏ i, (if a i && b i then (-1 : ℂ) else 1)) = 1 := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    cases a i <;> cases b i <;> simp
  have hconj : (pauliU b a).valᴴ * (pauliU b a).valᴴ = ((pauliU b a).val * (pauliU b a).val)ᴴ :=
    (Matrix.conjTranspose_mul _ _).symm
  calc
    (pauliU b a).val * ((pauliU b a).val * M * (pauliU b a).valᴴ) * (pauliU b a).valᴴ
      = ((pauliU b a).val * (pauliU b a).val) * M * ((pauliU b a).valᴴ * (pauliU b a).valᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = ((∏ i, (if a i && b i then (-1 : ℂ) else 1)) • (1 : Matrix (Qubits n) (Qubits n) ℂ)) * M *
          ((∏ i, (if a i && b i then (-1 : ℂ) else 1)) • (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ := by
          rw [hconj, hsq]
    _ = ((∏ i, (if a i && b i then (-1 : ℂ) else 1)) *
          star (∏ i, (if a i && b i then (-1 : ℂ) else 1))) • M := by
          simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm]
    _ = M := by rw [hstar, one_smul]

/-! ## Pauli–BB84 measurement commutation (`pauliN_measBB84_case`) -/

private def pauliSign1 (θ b a y : Bool) : ℂ :=
  if θ then (if y && b then -1 else 1)
  else (if a && xor y b then -1 else 1)

private theorem bmat_mul_pauli1 (θ b a y x : Bool) :
    (bmat θ * pauli1 b a) y x =
      pauliSign1 θ b a y * bmat θ (xor y (if θ then a else b)) x := by
  cases θ <;> cases b <;> cases a <;> cases y <;> cases x <;>
    simp [Matrix.mul_apply, bmat, hm, pauli1, pauliSign1, Matrix.one_apply]

private theorem pauliSign1_mul_star (θ b a y : Bool) :
    pauliSign1 θ b a y * star (pauliSign1 θ b a y) = 1 := by
  simp only [pauliSign1]
  cases θ <;> cases b <;> cases a <;> cases y <;> simp

private theorem bm_mul_pauliMat {n : ℕ} (θ b a y x : Bits n) :
    (bm θ * pauliMat b a) y x =
      (∏ i, pauliSign1 (θ i) (b i) (a i) (y i)) * bm θ (mdiFlip y θ b a) x := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : Bits n,
      bm θ y z * pauliMat b a z x =
      ∏ i, (bmat (θ i) (y i) (z i) * pauli1 (b i) (a i) (z i) (x i)) := fun z => by
    simp only [bm, pauliMat, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (zi : Bool) => bmat (θ i) (y i) zi * pauli1 (b i) (a i) zi (x i))]
  have h1 : ∀ i, ∑ zi : Bool, bmat (θ i) (y i) zi * pauli1 (b i) (a i) zi (x i) =
      pauliSign1 (θ i) (b i) (a i) (y i) * bmat (θ i) (mdiFlip y θ b a i) (x i) := fun i => by
    simpa [Matrix.mul_apply, mdiFlip, mdiCorr] using bmat_mul_pauli1 (θ i) (b i) (a i) (y i) (x i)
  simp_rw [h1, Finset.prod_mul_distrib]
  rfl

/-- Applying `pauliN b a` to a qubit register before measuring in BB84 basis `θ` is identical to
measuring in basis `θ` and flipping the classical outcome by `mdiCorr θ b a`. -/
theorem pauliN_measBB84_case {n : ℕ} {L R D : QSys} (θ b a : Bits n)
    (k : Bits n → (L ⊗ R ⟶ D)) :
    AC.Register.case (L := L) (R := R)
      (L ◁ ((pauliN b a ≫ measBB84 θ) ▷ R)) k =
    AC.Register.case (L := L) (R := R)
      (L ◁ (measBB84 θ ▷ R)) (fun y => k (mdiFlip y θ b a)) := by
  let _ := L.fintype; let _ := R.fintype; let _ := D.fintype
  let _ := L.decEq; let _ := R.decEq; let _ := D.decEq
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨l₁, x₁, r₁⟩ ⟨l₂, x₂, r₂⟩ => ?_
  have hsingle : (Matrix.single (l₁, x₁, r₁) (l₂, x₂, r₂) (1 : ℂ) :
      Matrix (L ⊗ (Qubits n ⊗ R) : QSys) _ ℂ) =
      (Matrix.single l₁ l₂ 1) ⊗ₖ ((Matrix.single x₁ x₂ 1) ⊗ₖ (Matrix.single r₁ r₂ 1)) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases h1 : l₁ = a₁
    · subst h1
      by_cases h2 : l₂ = a₂
      · subst h2
        by_cases h3 : x₁ = b₁
        · subst h3
          by_cases h4 : x₂ = b₂
          · subst h4
            by_cases h5 : r₁ = c₁
            · subst h5
              by_cases h6 : r₂ = c₂
              · subst h6; simp
              · simp [h6]
            · simp [h5]; rintro ⟨⟩; exact (h5 rfl).elim
          · simp [h4]
        · simp [h3]; rintro ⟨⟩; exact (h3 rfl).elim
      · simp [h2]
    · simp [h1]; rintro ⟨⟩; exact (h1 rfl).elim
  rw [hsingle]
  simp only [QSys.register_case, QSys.mm_case, QSys.caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine (Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ Pi.instFintype)) (fun _ _ => rfl)).trans ?_
  refine (Fintype.sum_equiv (mdiFlipEquiv θ b a)
    (fun y => QSys.mm (k (mdiFlip y θ b a)) (QSys.select (L := L) (R := R) y
      (QSys.mm (L ◁ (measBB84 θ ▷ R)) ((Matrix.single l₁ l₂ 1) ⊗ₖ ((Matrix.single x₁ x₂ 1) ⊗ₖ (Matrix.single r₁ r₂ 1))))))
    (fun y => QSys.mm (k y) (QSys.select (L := L) (R := R) y
      (QSys.mm (L ◁ ((pauliN b a ≫ measBB84 θ) ▷ R)) ((Matrix.single l₁ l₂ 1) ⊗ₖ ((Matrix.single x₁ x₂ 1) ⊗ₖ (Matrix.single r₁ r₂ 1))))))
    fun y => ?_).symm.trans
    (Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim Pi.instFintype _)) (fun _ _ => rfl))
  have hdiag : (QSys.mm (pauliN b a ≫ measBB84 θ) (Matrix.single x₁ x₂ 1)) (mdiFlip y θ b a) (mdiFlip y θ b a) =
      (QSys.mm (measBB84 θ) (Matrix.single x₁ x₂ 1)) y y := by
    rw [QSys.mm_comp, LinearMap.comp_apply, mm_pauliN]
    have hmeas_eq : ∀ N, QSys.mm (measBB84 θ) N = (bu θ).val * N * (bu θ).valᴴ := fun _ => rfl
    rw [hmeas_eq, hmeas_eq]
    have hmul : (bu θ).val * ((pauliU b a).val * Matrix.single x₁ x₂ 1 * (pauliU b a).valᴴ) * (bu θ).valᴴ =
        ((bu θ).val * (pauliU b a).val) * Matrix.single x₁ x₂ 1 * ((bu θ).val * (pauliU b a).val)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    have hmat_eq : ∀ z₁ z₂, ((bu θ).val * (pauliU b a).val) z₁ z₂ = (bm θ * pauliMat b a) z₁ z₂ := fun z₁ z₂ => by
      simp only [Matrix.mul_apply, bu, pauliU]
      exact Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) (fun _ _ => rfl)
    have h1 : ∀ (U : Matrix (Qubits n) (Qubits n) ℂ) (y₀ : Bits n),
        (U * Matrix.single x₁ x₂ (1 : ℂ) * Uᴴ) y₀ y₀ = U y₀ x₁ * star (U y₀ x₂) := by
      intro U y₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, ite_and,
        mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1, h1, hmat_eq, hmat_eq, bm_mul_pauliMat, bm_mul_pauliMat, mdiFlip_mdiFlip, star_mul']
    change _ = bm θ y x₁ * star (bm θ y x₂)
    have hs : (∏ i, pauliSign1 (θ i) (b i) (a i) (mdiFlip y θ b a i)) *
        star (∏ i, pauliSign1 (θ i) (b i) (a i) (mdiFlip y θ b a i)) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => pauliSign1_mul_star _ _ _ _
    linear_combination bm θ y x₁ * star (bm θ y x₂) * hs
  have hsel : QSys.select (L := L) (R := R) (mdiFlip y θ b a)
      (QSys.mm (L ◁ ((pauliN b a ≫ measBB84 θ) ▷ R)) ((Matrix.single l₁ l₂ 1) ⊗ₖ ((Matrix.single x₁ x₂ 1) ⊗ₖ (Matrix.single r₁ r₂ 1)))) =
      QSys.select (L := L) (R := R) y
      (QSys.mm (L ◁ (measBB84 θ ▷ R)) ((Matrix.single l₁ l₂ 1) ⊗ₖ ((Matrix.single x₁ x₂ 1) ⊗ₖ (Matrix.single r₁ r₂ 1)))) := by
    rw [QSys.mm_whiskerLeft, kron_map_of_kron_state, QSys.mm_whiskerRight, kron_map_of_kron_state,
      QSys.mm_whiskerLeft, kron_map_of_kron_state, QSys.mm_whiskerRight, kron_map_of_kron_state]
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [QSys.select, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hdiag]
  simp only [mdiFlipEquiv, Equiv.coe_fn_mk, hsel]

/-! ## `n`-qubit Bell-basis measurement (`bellMeasN`) -/

/-- Single-pair Bell-basis change-of-basis matrix: row `(b, a)` is `⟨Φ_{b,a}|`. -/
def bellMat1 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun ba xy => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * pauli1 ba.1 ba.2 xy.2 xy.1

private theorem inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ)⁻¹) * ((Real.sqrt 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h]; norm_num

theorem bellMat1_mul_conjTranspose : bellMat1 * bellMat1ᴴ = 1 := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, sum_bool, bellMat1, pauli1, star_mul', Complex.star_def]
  cases b₁ <;> cases a₁ <;> cases b₂ <;> cases a₂ <;>
    simp <;> linear_combination (2 : ℂ) * inv_sqrt_two_sq

theorem bellMat1_conjTranspose_mul : bellMat1ᴴ * bellMat1 = 1 := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, sum_bool, bellMat1, pauli1, star_mul', Complex.star_def]
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
    simp <;> linear_combination (2 : ℂ) * inv_sqrt_two_sq

/-- `n`-fold Bell-basis change-of-basis matrix `Matrix (AC.reg QSys (Bits n × Bits n)) (Qubits n ⊗ Qubits n) ℂ`. -/
def bellMatN (n : ℕ) : Matrix (AC.reg QSys (Bits n × Bits n) : QSys) (Qubits n ⊗ Qubits n : QSys) ℂ :=
  fun ba xy => ∏ i, bellMat1 (ba.1 i, ba.2 i) (xy.1 i, xy.2 i)

theorem bellMatN_isometry (n : ℕ) : (bellMatN n)ᴴ * bellMatN n = 1 := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  let e : (Bits n × Bits n) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun ba i => (ba.1 i, ba.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hsum : ∑ ba ∈ @Finset.univ (AC.reg QSys (Bits n × Bits n)).carrier (AC.reg QSys (Bits n × Bits n)).fintype,
        (bellMatN n)ᴴ (x₁, y₁) ba * bellMatN n ba (x₂, y₂) =
      ∑ f : Fin n → Bool × Bool,
        ∏ i, (bellMat1ᴴ (x₁ i, y₁ i) (f i) * bellMat1 (f i) (x₂ i, y₂ i)) := by
    refine (Finset.sum_congr (congrArg (@Finset.univ (Bits n × Bits n))
      (Subsingleton.elim _ (@instFintypeProd (Bits n) (Bits n) Pi.instFintype Pi.instFintype)))
      (fun _ _ => rfl)).trans ?_
    refine Fintype.sum_equiv e _ _ fun ba => ?_
    simp only [bellMatN, Matrix.conjTranspose_apply, star_prod, ← Finset.prod_mul_distrib, e,
      Equiv.coe_fn_mk]
  change (∑ ba ∈ @Finset.univ (AC.reg QSys (Bits n × Bits n)).carrier (AC.reg QSys (Bits n × Bits n)).fintype,
        (bellMatN n)ᴴ (x₁, y₁) ba * bellMatN n ba (x₂, y₂)) = _
  rw [hsum, ← Fintype.prod_sum (fun i (ba : Bool × Bool) =>
    bellMat1ᴴ (x₁ i, y₁ i) ba * bellMat1 ba (x₂ i, y₂ i))]
  have h1 : ∀ i, ∑ ba : Bool × Bool, bellMat1ᴴ (x₁ i, y₁ i) ba * bellMat1 ba (x₂ i, y₂ i) =
      if (x₁ i, y₁ i) = (x₂ i, y₂ i) then 1 else 0 := fun i => by
    have := congrFun (congrFun bellMat1_conjTranspose_mul (x₁ i, y₁ i)) (x₂ i, y₂ i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [h1]
  by_cases h : (x₁, y₁) = (x₂, y₂)
  · cases h; simp
  · rw [ite_eq_right_iff.mpr fun h' => (h h').elim]
    obtain ⟨i, hi⟩ : ∃ i, (x₁ i, y₁ i) ≠ (x₂ i, y₂ i) := by
      by_contra hall
      exact h (Prod.ext
        (funext fun i => by
          by_contra hi
          exact hall ⟨i, fun h' => hi (congrArg Prod.fst h')⟩)
        (funext fun i => by
          by_contra hi
          exact hall ⟨i, fun h' => hi (congrArg Prod.snd h')⟩))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h' => (hi h').elim)

/-- `n`-fold Bell-basis measurement `Qubits n ⊗ Qubits n ⟶ AC.reg QSys (Bits n × Bits n)`. -/
def bellMeasN (n : ℕ) : Qubits n ⊗ Qubits n ⟶ AC.reg QSys (Bits n × Bits n) where
  toLinearMap := MatrixMap.conj (bellMatN n)
  cp := MatrixMap.conj_isCompletelyPositive _
  TP M := by
    change (bellMatN n * M * (bellMatN n)ᴴ).trace = M.trace
    rw [Matrix.trace_mul_cycle, bellMatN_isometry n, Matrix.one_mul]

theorem mm_bellMeasN (n : ℕ)
    (M : Matrix (Qubits n ⊗ Qubits n : QSys) (Qubits n ⊗ Qubits n : QSys) ℂ) :
    QSys.mm (bellMeasN n) M = bellMatN n * M * (bellMatN n)ᴴ := rfl

/-! ## Entanglement Swapping (`eprN_eprN_bellMeasN_case`) -/

/-- Routing isomorphism `(A ⊗ A') ⊗ (B ⊗ B') ⟶ (A ⊗ B) ⊗ (A' ⊗ B')`. -/
def swapMid (n : ℕ) :
    (Qubits n ⊗ Qubits n) ⊗ (Qubits n ⊗ Qubits n) ⟶ (Qubits n ⊗ Qubits n) ⊗ (Qubits n ⊗ Qubits n) :=
  (α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).hom ≫
  (Qubits n ◁ ((α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
    ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
    (α_ (Qubits n) (Qubits n) (Qubits n)).hom)) ≫
  (α_ (Qubits n) (Qubits n) (Qubits n ⊗ Qubits n)).inv

private theorem bellMatN_eq_pauliMat (n : ℕ) (b a x y : Bits n) :
    bellMatN n (b, a) (x, y) = ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ n) * pauliMat b a y x := by
  simp only [bellMatN, bellMat1, pauliMat, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem card_bits_prod (n : ℕ) [inst : Fintype (Bits n × Bits n)] :
    @Fintype.card (Bits n × Bits n) inst = 4 ^ n := by
  rw [Subsingleton.elim inst (@instFintypeProd (Bits n) (Bits n) inferInstance inferInstance)]
  rw [Fintype.card_prod, card_bits_any, ← mul_pow]
  norm_num

/-- **Entanglement Swapping**: preparing two copies of `eprN n` (`(A, A')` and `(B, B')`) and
measuring `(A', B')` in the `n`-fold Bell basis `bellMeasN n` yields a uniformly random outcome
`ba = (b, a) : Bits n × Bits n` while projecting `(A, B)` onto `(Qubits n ◁ pauliN b a)` applied
to `eprN n`. -/
theorem eprN_eprN_bellMeasN_case {n : ℕ} {D : QSys}
    (k : Bits n × Bits n → (Qubits n ⊗ Qubits n ⟶ D)) :
    ((λ_ (𝟙_ QSys)).inv ≫ (eprN n ⊗ₘ eprN n)) ≫
      AC.Register.case (L := Qubits n ⊗ Qubits n) (R := 𝟙_ QSys)
        (swapMid n ≫ ((Qubits n ⊗ Qubits n) ◁ bellMeasN n) ≫
          ((Qubits n ⊗ Qubits n) ◁ (ρ_ _).inv))
        (fun ba => (ρ_ (Qubits n ⊗ Qubits n)).hom ≫ k ba) =
    ACLang.sample (C := QSys) (Bits n × Bits n) fun ba =>
      eprN n ≫ (Qubits n ◁ pauliN ba.1 ba.2) ≫ k ba := by
  let _ := D.fintype; let _ := D.decEq
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun u v => ?_
  obtain ⟨⟩ := u; obtain ⟨⟩ := v
  let M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ := single PUnit.unit PUnit.unit 1
  simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
    QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr (congrArg (@Finset.univ (Bits n × Bits n)) (Subsingleton.elim _ _)) fun ba _ => ?_
  rcases ba with ⟨b, a⟩
  rw [← LinearMap.map_smul]
  congr 1
  ext ⟨(x₁ : Bits n), (y₁ : Bits n)⟩ ⟨(x₂ : Bits n), (y₂ : Bits n)⟩
  have hepr_sum : QSys.mm (eprN n) M =
      ∑ x : Bits n, ∑ x' : Bits n, (((2 : ℝ) ^ n)⁻¹ : ℂ) •
        qkron (Matrix.single x x' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
          (Matrix.single x x' (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) := by
    ext ⟨(u₁ : Bits n), (v₁ : Bits n)⟩ ⟨(u₂ : Bits n), (v₂ : Bits n)⟩
    simp only [mm_eprN, M, qkron, Matrix.single_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single u₁]
    · rw [Finset.sum_eq_single u₂]
      · by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [h1, h2]
      · intro z _ hz; simp [hz]
      · simp
    · intro z _ hz; exact Finset.sum_eq_zero fun w _ => by simp [hz]
    · simp
  have hL :
      QSys.mm (ρ_ (Qubits n ⊗ Qubits n)).hom
        (QSys.select (L := Qubits n ⊗ Qubits n) (R := 𝟙_ QSys) (b, a)
          (QSys.mm ((Qubits n ⊗ Qubits n) ◁ (ρ_ _).inv)
            (QSys.mm ((Qubits n ⊗ Qubits n) ◁ bellMeasN n)
              (QSys.mm (swapMid n)
                (QSys.mm (eprN n ⊗ₘ eprN n) (QSys.mm (λ_ (𝟙_ QSys)).inv M))))))
        (x₁, y₁) (x₂, y₂) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        bellMatN n (b, a) (x₁, y₁) * star (bellMatN n (b, a) (x₂, y₂)) := by
    have hM1 : QSys.mm (λ_ (𝟙_ QSys)).inv M = qkron M M := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [M, qkron, kroneckerMap_apply]
    have hEpr : QSys.mm (eprN n ⊗ₘ eprN n) (qkron M M) = qkron (QSys.mm (eprN n) M) (QSys.mm (eprN n) M) := by
      simp only [qroute_simps]
    have hprod : qkron (QSys.mm (eprN n) M) (QSys.mm (eprN n) M) =
        ∑ u₁ : Bits n, ∑ u₂ : Bits n, ∑ v₁ : Bits n, ∑ v₂ : Bits n,
          ((((2 : ℝ) ^ n)⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ)) •
            qkron (qkron (Matrix.single u₁ u₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single u₁ u₂ 1))
              (qkron (Matrix.single v₁ v₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single v₁ v₂ 1)) := by
      rw [hepr_sum]
      ext ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ =>
        Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      ring
    have hswap1 : ∀ (u₁ u₂ v₁ v₂ : Bits n),
        QSys.mm (swapMid n)
          (qkron (qkron (Matrix.single u₁ u₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single u₁ u₂ 1))
            (qkron (Matrix.single v₁ v₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single v₁ v₂ 1))) =
        qkron (qkron (Matrix.single u₁ u₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single v₁ v₂ 1))
          (qkron (Matrix.single u₁ u₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single v₁ v₂ 1)) := by
      intro u₁ u₂ v₁ v₂
      simp only [swapMid, qroute_simps]
    have hbell1 : ∀ (u₁ u₂ v₁ v₂ : Bits n),
        (QSys.mm (bellMeasN n)
          (qkron (Matrix.single u₁ u₂ 1 : Matrix (Qubits n) (Qubits n) ℂ) (Matrix.single v₁ v₂ 1))) (b, a) (b, a) =
        bellMatN n (b, a) (u₁, v₁) * star (bellMatN n (b, a) (u₂, v₂)) := by
      intro u₁ u₂ v₁ v₂
      rw [mm_bellMeasN]
      have hsingle_pair : qkron (Matrix.single u₁ u₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
          (Matrix.single v₁ v₂ (1 : ℂ)) =
          (Matrix.single (u₁, v₁) (u₂, v₂) (1 : ℂ) : Matrix (Qubits n ⊗ Qubits n : QSys) _ ℂ) := by
        ext ⟨(p₁ : Bits n), (q₁ : Bits n)⟩ ⟨(p₂ : Bits n), (q₂ : Bits n)⟩
        simp only [qkron, Matrix.kroneckerMap_apply, Matrix.single_apply]
        by_cases h1 : u₁ = p₁
        · subst h1
          by_cases h2 : u₂ = p₂
          · subst h2
            by_cases h3 : v₁ = q₁
            · subst h3
              by_cases h4 : v₂ = q₂
              · subst h4; simp
              · simp [h4]
            · simp [h3]; rintro ⟨⟩; exact (h3 rfl).elim
          · simp [h2]
        · simp [h1]; rintro ⟨⟩; exact (h1 rfl).elim
      rw [hsingle_pair]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine (Finset.sum_eq_single (u₂, v₂)
        (fun z _ hz => mul_eq_zero_of_left (Finset.sum_eq_zero fun w _ => by simp [hz.symm]) _)
        (by simp)).trans ?_
      refine congrArg (· * star (bellMatN n (b, a) (u₂, v₂)))
        ((Finset.sum_eq_single (u₁, v₁) (fun z _ hz => by simp [hz.symm]) (by simp)).trans (by simp))
    rw [hM1, hEpr, hprod]
    simp only [map_sum, map_smul, hswap1, qroute_simps]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QSys.mm_rightUnitor_hom,
      QSys.select, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply, qkron, Matrix.kroneckerMap_apply,
      Matrix.single_apply, unitMat]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · rw [Finset.sum_eq_single y₁]
        · rw [Finset.sum_eq_single y₂]
          · simp only [and_self, ↓reduceIte, one_mul, mul_one]
            change _ * (QSys.mm (bellMeasN n) (qkron (Matrix.single x₁ x₂ 1) (Matrix.single y₁ y₂ 1))) (b, a) (b, a) = _
            rw [hbell1]; ring
          · intro z _ hz; simp [hz]
          · simp
        · intro z _ hz; exact Finset.sum_eq_zero fun w _ => by simp [hz]
        · simp
      · intro z _ hz; exact Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => by simp [hz]
      · simp
    · intro z _ hz; exact Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ =>
        Finset.sum_eq_zero fun w₃ _ => by simp [hz]
    · simp
  have hR :
      (invCard (Bits n × Bits n) •
        (QSys.mm (Qubits n ◁ pauliN b a) (QSys.mm (eprN n) M))) (x₁, y₁) (x₂, y₂) =
      ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        pauliMat b a y₁ x₁ * star (pauliMat b a y₂ x₂) := by
    rw [hepr_sum]
    have hpauli1 : ∀ (u₁ u₂ : Bits n),
        (QSys.mm (pauliN b a) (Matrix.single u₁ u₂ 1)) y₁ y₂ =
        pauliMat b a y₁ u₁ * star (pauliMat b a y₂ u₂) := by
      intro u₁ u₂
      rw [mm_pauliN]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine (Finset.sum_eq_single u₂
        (fun z _ hz => mul_eq_zero_of_left (Finset.sum_eq_zero fun w _ => by simp [hz.symm]) _)
        (by simp)).trans ?_
      refine congrArg (· * star ((pauliU b a).val y₂ u₂))
        ((Finset.sum_eq_single u₁ (fun z _ hz => by simp [hz.symm]) (by simp)).trans (by simp [pauliU]))
    simp only [invCard, card_bits_prod, map_sum, map_smul, qroute_simps]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, qkron, Matrix.kroneckerMap_apply,
      hpauli1, Matrix.single_apply]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · simp; ring
      · intro z _ hz; simp [hz]
      · simp
    · intro z _ hz; exact Finset.sum_eq_zero fun w _ => by simp [hz]
    · simp
  rw [hL, hR, bellMatN_eq_pauliMat, bellMatN_eq_pauliMat,
    star_mul', star_pow, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.star_def]
  have hpow : ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ n) * ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) ^ n) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    rw [← mul_pow, inv_sqrt_two_sq, one_div, inv_pow]; push_cast; rfl
  have hpow4 : ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    push_cast
    rw [← mul_inv, ← mul_pow]; norm_num
  rw [hpow4]
  linear_combination (((2 : ℝ) ^ n)⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
    pauliMat b a y₁ x₁ * star (pauliMat b a y₂ x₂) * hpow

/-! ## Maximally mixed `n`-qubit state and honest MDI-QKD equivalence -/

/-- The maximally mixed `n`-qubit state `I / 2^n : 𝟙_ QSys ⟶ Qubits n`. -/
def maxMixedN (n : ℕ) : 𝟙_ QSys ⟶ Qubits n :=
  ACLang.Uniform.unif (C := QSys) (X := Bits n)

theorem mm_maxMixedN (n : ℕ) :
    QSys.mm (maxMixedN n) (Matrix.single PUnit.unit PUnit.unit 1) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  rw [maxMixedN, QSys.unif_eq, QSys.mm_unif]
  ext (x : Bits n) (y : Bits n)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
    ite_true, and_self, smul_eq_mul, invCard, card_bits_any]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp
  · simp only [h, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun z _ => by
      by_cases hzx : z = x
      · subst hzx; simp [h]
      · simp [hzx]

theorem pauliN_maxMixedN {n : ℕ} (b a : Bits n) :
    maxMixedN n ≫ pauliN b a = maxMixedN n := by
  apply QSys.hom_ext
  change QSys.mm (maxMixedN n ≫ pauliN b a) = QSys.mm (maxMixedN n)
  refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
  rw [QSys.mm_comp, LinearMap.comp_apply, mm_pauliN, mm_maxMixedN, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  congr 1
  have hU := (pauliU b a).prop
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  exact hU

/-- Measuring `maxMixedN n` in any BB84 basis `θ` produces a uniformly random outcome `x : Bits n`. -/
theorem maxMixedN_measBB84_case {n : ℕ} {D : QSys} (θ : Bits n) (k : Bits n → (𝟙_ QSys ⟶ D)) :
    maxMixedN n ≫ AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
      (measBB84 θ ≫ (λ_ _).inv ≫ (𝟙_ QSys ◁ (ρ_ _).inv))
      (fun x => (λ_ (𝟙_ QSys)).hom ≫ k x) =
    ACLang.sample (C := QSys) (Bits n) k := by
  let _ := D.fintype; let _ := D.decEq
  apply QSys.hom_ext
  change QSys.mm _ = QSys.mm _
  refine mm_ext fun ⟨⟩ ⟨⟩ => ?_
  have hmeas_unif : QSys.mm (measBB84 θ) ((((2 : ℝ) ^ n)⁻¹ : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    change (bu θ).val * ((((2 : ℝ) ^ n)⁻¹ : ℂ) • 1) * (bu θ).valᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1
    have hU := (bu θ).prop
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
    exact hU
  simp only [QSys.mm_comp, LinearMap.comp_apply, QSys.register_case, QSys.mm_case, QSys.caseMap,
    QSys.mm_sample, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, mm_maxMixedN, hmeas_unif]
  refine Finset.sum_congr (congrArg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun x _ => ?_
  rw [← LinearMap.map_smul]
  congr 1
  ext ⟨⟩ ⟨⟩
  simp [QSys.mm_leftUnitor_hom, QSys.mm_leftUnitor_inv, QSys.mm_rightUnitor_inv, QSys.select,
    MatrixMap.submatrix, Matrix.submatrix_apply, invCard]

end ACMDIQKD

end
