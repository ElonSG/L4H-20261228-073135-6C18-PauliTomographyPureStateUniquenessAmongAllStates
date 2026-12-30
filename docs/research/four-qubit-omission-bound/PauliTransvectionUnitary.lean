import FrozenPauliProduct

open Matrix Unitary Finset

namespace PauliTomography

theorem pauliProductSign_cases {n : ℕ} (p q : PauliLabel n) :
    pauliProductSign p q = 1 ∨ pauliProductSign p q = -1 := by
  unfold pauliProductSign
  have h (a : Fin n) : pauliLetterSign (p a) (q a) = 1 ∨ pauliLetterSign (p a) (q a) = -1 := by
    unfold pauliLetterSign
    split <;> simp
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rcases h a with ha | ha <;> rcases ih with ht | ht <;> simp [Finset.prod_insert hat, ha, ht]

private theorem transvection_dagger {n : ℕ} (A : RegisterMatrix n) (hA : A.IsHermitian) :
    ((1 : RegisterMatrix n) + Complex.I • A)ᴴ = 1 - Complex.I • A := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hA.eq]
  rw [show star Complex.I = -Complex.I by simp, neg_smul, sub_eq_add_neg]

private theorem unscaled_unitary {n : ℕ} (A : RegisterMatrix n) (hA : A * A = 1) :
    ((1 : RegisterMatrix n) - Complex.I • A) * (1 + Complex.I • A) =
      (2 : ℂ) • (1 : RegisterMatrix n) := by
  rw [sub_eq_add_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.neg_mul, smul_add, smul_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg, hA]
  rw [two_smul ℂ]
  abel

private theorem inverse_scale {n : ℕ} (A : RegisterMatrix n) (hA : A * A = 1) :
    ((1 : RegisterMatrix n) + Complex.I • A) * (1 - Complex.I • A) =
      (2 : ℂ) • (1 : RegisterMatrix n) := by
  have hneg : (-A) * (-A) = 1 := by simpa using hA
  simpa only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using unscaled_unitary (-A) hneg

private noncomputable def cliffordScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem cliffordScale_real : star cliffordScale = cliffordScale := by
  simp [cliffordScale]

private theorem cliffordScale_sq : cliffordScale * cliffordScale * 2 = 1 := by
  unfold cliffordScale
  have h : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact_mod_cast (show (Real.sqrt (2 : ℝ))⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 by
    rw [← mul_inv, h]
    norm_num)

private theorem scaled_clifford_unitary {n : ℕ} (A : RegisterMatrix n)
    (hA : A.IsHermitian) (hsq : A * A = 1) :
    cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A) ∈ unitary (RegisterMatrix n) := by
  rw [Unitary.mem_iff]
  change (cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A))ᴴ *
      (cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A)) = 1 ∧
    (cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A)) *
      (cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A))ᴴ = 1
  rw [Matrix.conjTranspose_smul, transvection_dagger _ hA, cliffordScale_real]
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, unscaled_unitary _ hsq, smul_smul,
      cliffordScale_sq, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inverse_scale _ hsq, smul_smul,
      cliffordScale_sq, one_smul]

/-- The Pauli quarter-turn implements the binary symplectic transvection
about the corresponding Pauli label. -/
noncomputable def pauliQuarterTurn {n : ℕ} (d : PauliLabel n) : unitary (RegisterMatrix n) :=
  ⟨cliffordScale • (1 + Complex.I • pauliObservable d),
    scaled_clifford_unitary _ (observable_isHermitian d) (frozen_observable_square d)⟩

theorem pauliQuarterTurn_action {n : ℕ} (d q : PauliLabel n) :
    let q' := if pauliProductSign d q = 1 then q else pauliLabelAdd d q
    ∃ s : ℂ, s ≠ 0 ∧
      conjStarAlgAut ℂ (RegisterMatrix n) (pauliQuarterTurn d) (pauliObservable q) =
        s • pauliObservable q' := by
  let A := pauliObservable d
  let B := pauliObservable q
  let C := conjStarAlgAut ℂ (RegisterMatrix n) (pauliQuarterTurn d)
  have hA : A.IsHermitian := observable_isHermitian d
  have hs : A * A = 1 := frozen_observable_square d
  have hform :
      C B = (cliffordScale * cliffordScale) •
        (((1 : RegisterMatrix n) + Complex.I • A) * B * (1 - Complex.I • A)) := by
    unfold C
    rw [conjStarAlgAut_apply]
    change (cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A)) * B *
      (cliffordScale • ((1 : RegisterMatrix n) + Complex.I • A))ᴴ = _
    rw [Matrix.conjTranspose_smul, transvection_dagger _ hA, cliffordScale_real,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : A * B = pauliProductSign d q • (B * A) := observable_swap d q
  have hexpand :
      ((1 : RegisterMatrix n) + Complex.I • A) * B * (1 - Complex.I • A) =
        B + A * B * A + Complex.I • (A * B) - Complex.I • (B * A) := by
    rw [sub_eq_add_neg]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    abel
  change ∃ s : ℂ, s ≠ 0 ∧ C B = s • pauliObservable _
  rw [hform, hexpand]
  rcases pauliProductSign_cases d q with hc | ha
  · rw [hc, ite_eq_left (show (1 : ℂ) = 1 from rfl), ← show B = pauliObservable q from rfl]
    rw [hc, one_smul] at hprod
    have hABA : A * B * A = B := by
      rw [hprod, Matrix.mul_assoc, hs, Matrix.mul_one]
    refine ⟨1,one_ne_zero,?_⟩
    rw [hABA, hprod, add_sub_cancel_right, ← two_smul ℂ, smul_smul, cliffordScale_sq]
  · rw [ha, ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1)]
    rw [ha, neg_one_smul] at hprod
    have hABA : A * B * A = -B := by
      rw [hprod, Matrix.neg_mul, Matrix.mul_assoc, hs, Matrix.mul_one]
    have hneg : -(B * A) = A * B := hprod.symm
    have hab : A * B = pauliProductPhase d q • pauliObservable (pauliLabelAdd d q) := observable_product d q
    refine ⟨Complex.I * pauliProductPhase d q, mul_ne_zero Complex.I_ne_zero (pauliProductPhase_ne_zero _ _), ?_⟩
    rw [hABA, add_neg_cancel, zero_add, sub_eq_add_neg, ← smul_neg, hneg, ← two_smul ℂ,
      smul_smul, cliffordScale_sq, one_smul, hab, smul_smul]

end PauliTomography

#print axioms PauliTomography.pauliQuarterTurn_action
