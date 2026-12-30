import SingleActiveInertia
import HilbertSumRigidity
import FourierWeightConcentration

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

abbrev NonzeroThree := {χ : CentralThree // χ ≠ 0}
abbrev NonidentitySingle := {p : PauliLabel 1 // p ≠ 0}

noncomputable def singleCoefficient (A : RegisterMatrix 1) (p : PauliLabel 1) : ℝ :=
  (observableCoordinate A p).re

noncomputable def singleTraceless (A : RegisterMatrix 1) : EuclideanSpace ℝ NonidentitySingle :=
  WithLp.toLp 2 (fun p => singleCoefficient A p)

theorem centralThree_split {M : Type*} [AddCommMonoid M] (f : CentralThree → M) :
    (∑ χ, f χ) = f 0 + ∑ χ : NonzeroThree, f χ := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : CentralThree)), add_comm]
  congr 1

theorem single_identity_coeff (A : RegisterMatrix 1) :
    singleCoefficient A 0 = A.trace.re / 2 := by
  unfold singleCoefficient observableCoordinate
  rw [show pauliObservable (0 : PauliLabel 1) = 1 from pauliObservable_identity,
    Matrix.one_mul, pow_one, show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]

theorem singleCoefficient_neg (A : RegisterMatrix 1) (p : PauliLabel 1) :
    singleCoefficient (-A) p = -singleCoefficient A p := by
  unfold singleCoefficient observableCoordinate
  rw [Matrix.mul_neg, Matrix.trace_neg, neg_div, Complex.neg_re]

theorem singleCoefficient_smul (t : ℝ) (A : RegisterMatrix 1) (p : PauliLabel 1) :
    singleCoefficient ((t : ℂ) • A) p = t * singleCoefficient A p := by
  unfold singleCoefficient observableCoordinate
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  simp [Complex.mul_re]

theorem single_traceless_parseval (A : RegisterMatrix 1) (hA : A.IsHermitian) :
    ‖singleTraceless A‖ ^ 2 = (A * A).trace.re / 2 - (A.trace.re / 2) ^ 2 := by
  classical
  have hexp : A = ∑ p, (singleCoefficient A p : ℂ) • pauliObservable p := by
    simpa only [singleCoefficient, observableCoordinate_ofReal hA] using
      eq_sum_observableCoordinate (pauliTraceOrthogonal 1) A
  have horth : ∀ p q : PauliLabel 1,
      (pauliObservable p * pauliObservable q).trace = if p = q then (2 : ℂ)^1 else 0 :=
    pauliTraceOrthogonal 1
  have hsq : (A * A).trace.re = 2 * ∑ p, singleCoefficient A p ^ 2 := by
    conv_lhs => rw [hexp]
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, horth, Finset.mul_sum, pow_two,
      mul_comm]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hs (f : PauliLabel 1 → ℝ) : (∑ p, f p) = f 0 + ∑ p : NonidentitySingle, f p := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : PauliLabel 1)), add_comm]
    congr 1
  rw [hs,single_identity_coeff] at hsq
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ p : NonidentitySingle, singleCoefficient A p ^ 2) = _
  linarith

private theorem trace_re_nonneg_single {A : RegisterMatrix 1} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := by
  rw [trace_re_eq_eigenvalue_sum hA.isHermitian]
  exact Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i

theorem single_psd_norm_bound (A : RegisterMatrix 1) (hA : A.PosSemidef) :
    ‖singleTraceless A‖ ≤ A.trace.re / 2 ∧
      (‖singleTraceless A‖ = A.trace.re / 2 → A.rank ≤ 1) := by
  have hs := div_nonneg (trace_re_nonneg_single hA) (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨hle,heq⟩ := psd_square_trace_bound hA
  have hcoord := single_traceless_parseval A hA.isHermitian
  refine ⟨(sq_le_sq₀ (norm_nonneg _) hs).mp (by rw [hcoord]; nlinarith), fun h => heq ?_⟩
  rw [h] at hcoord
  nlinarith

theorem single_one_positive_norm_bound (P : RegisterMatrix 1)
    (hP : P.IsHermitian) (hp : positiveCount hP = 1) (ht : 0 ≤ P.trace.re) :
    P.trace.re / 2 ≤ ‖singleTraceless P‖ ∧
      (‖singleTraceless P‖ = P.trace.re / 2 → P.PosSemidef ∧ P.rank = 1) := by
  have hs := div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨hle,heq⟩ := one_positive_square_trace_bound hP hp ht
  have hcoord := single_traceless_parseval P hP
  refine ⟨(sq_le_sq₀ hs (norm_nonneg _)).mp (by rw [hcoord]; nlinarith), fun h => heq ?_⟩
  rw [h] at hcoord
  nlinarith

theorem single_trace_eq_of_re_eq {P Q : RegisterMatrix 1}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (he : P.trace.re = Q.trace.re) :
    P.trace = Q.trace := by
  have him {H : RegisterMatrix 1} (hH : H.IsHermitian) : H.trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star H.trace = H.trace
    rw [← Matrix.trace_conjTranspose, hH.eq]
  apply Complex.ext he
  rw [him hP,him hQ]

/-- Spectral and Hilbert-space equality concentrate arbitrary missing
frequencies in the single-active physical block family. -/
theorem single_active_saturation (P : RegisterMatrix 1) (hP : P.IsHermitian)
    (hp : positiveCount hP = 1)
    (A : NonzeroThree → RegisterMatrix 1) (hA : ∀ χ, (A χ).PosSemidef)
    (htrace : ∑ χ : NonzeroThree, (A χ).trace.re = P.trace.re)
    (z : PauliLabel 1 → CentralThree) (hz : z 0 = 0)
    (hwalsh : ∀ p ≠ 0, singleCoefficient P p =
      ∑ χ : NonzeroThree, binaryWalsh (z p) χ * singleCoefficient (A χ) p) :
    P.PosSemidef ∧ P.rank = 1 ∧
      ∃ t : NonzeroThree → ℝ, (∀ χ, 0 ≤ t χ) ∧ (∑ χ, t χ) = 1 ∧
        (∀ χ, (A χ).rank ≤ 1) ∧
        (∀ χ, (A χ).trace.re = t χ * P.trace.re) ∧
        ∀ χ p, singleCoefficient (A χ) p =
          t χ * binaryWalsh (z p) χ * singleCoefficient P p := by
  classical
  let s₀ := P.trace.re / 2
  let s (χ : NonzeroThree) := (A χ).trace.re / 2
  let v₀ := singleTraceless P
  let v (χ : NonzeroThree) : EuclideanSpace ℝ NonidentitySingle :=
    WithLp.toLp 2 (fun p => binaryWalsh (z p) χ * singleCoefficient (A χ) p)
  have hs (χ : NonzeroThree) : 0 ≤ s χ := div_nonneg (trace_re_nonneg_single (hA χ)) (by norm_num)
  have hssum : (∑ χ, s χ) = s₀ := by unfold s s₀; rw [← Finset.sum_div,htrace]
  have htrP : 0 ≤ P.trace.re := by
    rw [← htrace]
    exact Finset.sum_nonneg fun χ _ => trace_re_nonneg_single (hA χ)
  have hvsum : ∑ χ, v χ = v₀ := by
    ext p
    change (EuclideanSpace.equiv (𝕜 := ℝ) (ι := NonidentitySingle) (∑ χ, v χ)) p = _
    rw [map_sum,Finset.sum_apply]
    exact (hwalsh p p.property).symm
  have hvnorm (χ : NonzeroThree) : ‖v χ‖ = ‖singleTraceless (A χ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro p _
    change (binaryWalsh (z p) χ * singleCoefficient (A χ) p) ^ 2 = singleCoefficient (A χ) p ^ 2
    rw [mul_pow,binaryWalsh_sq,one_mul]
  have hlo := single_one_positive_norm_bound P hP hp htrP
  have hhi (χ : NonzeroThree) := single_psd_norm_bound (A χ) (hA χ)
  have hub (χ : NonzeroThree) : ‖v χ‖ ≤ s χ := (hvnorm χ).trans_le (hhi χ).1
  have hs₀ : 0 < s₀ := by
    have hn : 0 ≤ s₀ := div_nonneg htrP (by norm_num)
    by_contra! h
    have hz₀ := h.antisymm hn
    have hnorm : ‖v₀‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      calc
        ‖v₀‖ ≤ ∑ χ, ‖v χ‖ := by rw [← hvsum]; exact norm_sum_le _ _
        _ ≤ ∑ χ, s χ := Finset.sum_le_sum fun χ _ => hub χ
        _ = 0 := hssum.trans hz₀
    have hP' : P.PosSemidef ∧ P.rank = 1 := hlo.2 (hnorm.trans hz₀.symm)
    have hTre : P.trace.re = 0 := by dsimp [s₀] at hz₀; linarith
    have he := single_trace_eq_of_re_eq hP ((Matrix.PosSemidef.zero : (0 : RegisterMatrix 1).PosSemidef).isHermitian)
      (by simpa using hTre)
    have hP0 := hP'.1.trace_eq_zero_iff.mp (he.trans (Matrix.trace_zero _ _))
    have hr := hP'.2
    rw [hP0, Matrix.rank_zero] at hr
    omega
  obtain ⟨h₀,hall⟩ := proportional_of_norm_sum_saturation v s v₀ s₀ 1 hs₀ zero_lt_one hvsum hssum
    (by simpa only [one_mul] using hlo.1) (by simpa only [one_mul] using hub)
  simp only [one_mul] at h₀ hall
  obtain ⟨hPSD,hrP⟩ := hlo.2 h₀
  let t (χ : NonzeroThree) := s χ / s₀
  refine ⟨hPSD,hrP,t,(fun χ => div_nonneg (hs χ) hs₀.le),?_,?_,?_,?_⟩
  · unfold t
    rw [← Finset.sum_div,hssum,div_self hs₀.ne']
  · intro χ
    exact (hhi χ).2 ((hvnorm χ).symm.trans (hall χ).1)
  · intro χ
    have he : t χ * s₀ = s χ := div_mul_cancel₀ _ hs₀.ne'
    change t χ * (P.trace.re / 2) = (A χ).trace.re / 2 at he
    linarith
  · intro χ p
    by_cases hp₀ : p = 0
    · subst p
      rw [single_identity_coeff,single_identity_coeff,hz,binaryWalsh_zero_frequency,mul_one]
      exact (div_mul_cancel₀ (s χ) hs₀.ne').symm
    · have he := congrArg (fun W : EuclideanSpace ℝ NonidentitySingle => W ⟨p,hp₀⟩) (hall χ).2
      change binaryWalsh (z p) χ * singleCoefficient (A χ) p = t χ * singleCoefficient P p at he
      have hc := binaryWalsh_sq (z p) χ
      linear_combination binaryWalsh (z p) χ * he - singleCoefficient (A χ) p * hc

end PauliTomography

#print axioms PauliTomography.single_active_saturation
