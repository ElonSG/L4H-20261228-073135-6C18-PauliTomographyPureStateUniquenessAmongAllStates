import TracelessPauliCoordinates

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

theorem central_character_sq (z χ : CentralTwo) : centralCharacter z χ ^ 2 = 1 := by
  unfold centralCharacter
  split <;> norm_num

private theorem trace_re_nonneg {H : RegisterMatrix 2} (hH : H.PosSemidef) :
    0 ≤ H.trace.re := by
  rw [trace_re_eq_eigenvalue_sum hH.isHermitian]
  exact Finset.sum_nonneg fun i _ => hH.eigenvalues_nonneg i

/-- The norm inequality for a PSD block holds with equality only at rank
at most one. The norm omits the identity Pauli coordinate. -/
theorem psd_coordinate_norm_bound (A : RegisterMatrix 2) (hA : A.PosSemidef) :
    ‖tracelessPauliCoordinates A‖ ≤ Real.sqrt 3 * (A.trace.re / 4) ∧
      (‖tracelessPauliCoordinates A‖ = Real.sqrt 3 * (A.trace.re / 4) → A.rank ≤ 1) := by
  have hs : 0 ≤ A.trace.re / 4 := div_nonneg (trace_re_nonneg hA) (by norm_num)
  have hc : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hub, heq⟩ := psd_square_trace_bound hA
  have hcoord := traceless_norm_sq A hA.isHermitian
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc hs)).mp ?_, fun h => heq ?_⟩
  · rw [hcoord, mul_pow, hsq]
    nlinarith
  · rw [h, mul_pow, hsq] at hcoord
    nlinarith

/-- A block with one positive eigenvalue and nonnegative trace satisfies
the reverse coordinate bound. Equality forces PSD rank one. -/
theorem one_positive_coordinate_norm_bound (P : RegisterMatrix 2)
    (hP : P.IsHermitian) (hp : positiveCount hP = 1) (ht : 0 ≤ P.trace.re) :
    Real.sqrt 3 * (P.trace.re / 4) ≤ ‖tracelessPauliCoordinates P‖ ∧
      (‖tracelessPauliCoordinates P‖ = Real.sqrt 3 * (P.trace.re / 4) →
        P.PosSemidef ∧ P.rank = 1) := by
  have hs : 0 ≤ P.trace.re / 4 := div_nonneg ht (by norm_num)
  have hc : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, heq⟩ := one_positive_square_trace_bound hP hp ht
  have hcoord := traceless_norm_sq P hP
  refine ⟨(sq_le_sq₀ (mul_nonneg hc hs) (norm_nonneg _)).mp ?_, fun h => heq ?_⟩
  · rw [hcoord, mul_pow, hsq]
    nlinarith
  · rw [h, mul_pow, hsq] at hcoord
    nlinarith

/-- For an arbitrary missing-frequency choice, the signed active vectors
of all nonpositive blocks sum to the zero-block vector. A trace equality
then makes the norm bounds saturate simultaneously. -/
theorem incomplete_fibre_block_saturation
    (P : RegisterMatrix 2) (hP : P.IsHermitian) (hp : positiveCount hP = 1)
    (A : NonzeroCentral → RegisterMatrix 2) (hA : ∀ χ, (A χ).PosSemidef)
    (htrace : ∑ χ : NonzeroCentral, (A χ).trace.re = P.trace.re)
    (z : ActiveFour → CentralTwo) (hz : z 0 = 0)
    (hwalsh : ∀ x ≠ 0, activeCoefficient P x =
      ∑ χ : NonzeroCentral, centralCharacter (z x) χ * activeCoefficient (A χ) x) :
    P.PosSemidef ∧ P.rank = 1 ∧
      ∃ t : NonzeroCentral → ℝ, (∀ χ, 0 ≤ t χ) ∧ (∑ χ, t χ) = 1 ∧
        (∀ χ, (A χ).rank ≤ 1) ∧
        (∀ χ, (A χ).trace.re = t χ * P.trace.re) ∧
        ∀ χ x, activeCoefficient (A χ) x =
          t χ * centralCharacter (z x) χ * activeCoefficient P x := by
  classical
  let s₀ := P.trace.re / 4
  let s (χ : NonzeroCentral) := (A χ).trace.re / 4
  let c := Real.sqrt (3 : ℝ)
  let v₀ := tracelessPauliCoordinates P
  let v (χ : NonzeroCentral) : EuclideanSpace ℝ NonidentityActive :=
    WithLp.toLp 2 (fun x => centralCharacter (z x) χ * activeCoefficient (A χ) x)
  have hs (χ : NonzeroCentral) : 0 ≤ s χ := div_nonneg (trace_re_nonneg (hA χ)) (by norm_num)
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hssum : (∑ χ, s χ) = s₀ := by unfold s s₀; rw [← Finset.sum_div, htrace]
  have htrP : 0 ≤ P.trace.re := by rw [← htrace]; exact Finset.sum_nonneg fun χ _ => trace_re_nonneg (hA χ)
  have hvsum : ∑ χ, v χ = v₀ := by
    ext x
    change (EuclideanSpace.equiv (𝕜 := ℝ) (ι := NonidentityActive) (∑ χ, v χ)) x = _
    rw [map_sum, Finset.sum_apply]
    exact (hwalsh x x.property).symm
  have hvnorm (χ : NonzeroCentral) : ‖v χ‖ = ‖tracelessPauliCoordinates (A χ)‖ := by
    unfold v
    exact norm_sign_coordinates (tracelessPauliCoordinates (A χ))
      (fun x => centralCharacter (z x) χ) (fun x => central_character_sq (z x) χ)
  have hlo := one_positive_coordinate_norm_bound P hP hp htrP
  have hhi (χ : NonzeroCentral) := psd_coordinate_norm_bound (A χ) (hA χ)
  have hbound (χ : NonzeroCentral) : ‖v χ‖ ≤ c * s χ := (hvnorm χ).trans_le (hhi χ).1
  have hs₀ : 0 < s₀ := by
    have hn : 0 ≤ s₀ := div_nonneg htrP (by norm_num)
    by_contra! h
    have hz : s₀ = 0 := h.antisymm hn
    have hnorm : ‖v₀‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      calc
        ‖v₀‖ ≤ ∑ χ, ‖v χ‖ := by rw [← hvsum]; exact norm_sum_le _ _
        _ ≤ ∑ χ, c * s χ := Finset.sum_le_sum fun χ _ => hbound χ
        _ = 0 := by rw [← Finset.mul_sum, hssum, hz, mul_zero]
    have hP' : P.PosSemidef ∧ P.rank = 1 := hlo.2 (by
      change ‖v₀‖ = c * s₀
      rw [hnorm, hz, mul_zero])
    have hTre : P.trace.re = 0 := by dsimp [s₀] at hz; linarith
    have htim : P.trace.im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      change star P.trace = P.trace
      rw [← Matrix.trace_conjTranspose, hP.eq]
    have he : P.trace = 0 := Complex.ext (by simpa using hTre) (by simpa using htim)
    have hP0 := hP'.1.trace_eq_zero_iff.mp he
    have hr := hP'.2
    rw [hP0, Matrix.rank_zero] at hr
    omega
  obtain ⟨h₀,hall⟩ := proportional_of_norm_sum_saturation v s v₀ s₀ c hs₀ hc hvsum hssum hlo.1 hbound
  obtain ⟨hPpos,hrP⟩ := hlo.2 h₀
  let t (χ : NonzeroCentral) := s χ / s₀
  refine ⟨hPpos,hrP,t, (fun χ => div_nonneg (hs χ) hs₀.le), ?_, ?_, ?_, ?_⟩
  · unfold t
    rw [← Finset.sum_div, hssum, div_self hs₀.ne']
  · intro χ
    exact (hhi χ).2 ((hvnorm χ).symm.trans (hall χ).1)
  · intro χ
    have he : t χ * s₀ = s χ := div_mul_cancel₀ _ hs₀.ne'
    change t χ * (P.trace.re / 4) = (A χ).trace.re / 4 at he
    linarith
  · intro χ x
    by_cases hx : x = 0
    · subst x
      unfold activeCoefficient
      rw [identity_coordinate, identity_coordinate, hz]
      have hchar : centralCharacter 0 χ = 1 := by simp [centralCharacter]
      rw [hchar, mul_one]
      exact (div_mul_cancel₀ (s χ) hs₀.ne').symm
    · have he := congrArg (fun W : EuclideanSpace ℝ NonidentityActive => W ⟨x,hx⟩) (hall χ).2
      change centralCharacter (z x) χ * activeCoefficient (A χ) x = t χ * activeCoefficient P x at he
      have hc2 := central_character_sq (z x) χ
      linear_combination centralCharacter (z x) χ * he - activeCoefficient (A χ) x * hc2

end PauliTomography

#print axioms PauliTomography.incomplete_fibre_block_saturation
