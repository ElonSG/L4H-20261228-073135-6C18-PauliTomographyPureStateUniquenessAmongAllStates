import PhysicalPairKernel
import CompleteFibreGeometry
import IncompleteFibreSaturation

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem trace_eq_of_re_eq {P Q : RegisterMatrix 2}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (he : P.trace.re = Q.trace.re) :
    P.trace = Q.trace := by
  have him {H : RegisterMatrix 2} (hH : H.IsHermitian) : H.trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star H.trace = H.trace
    rw [← Matrix.trace_conjTranspose, hH.eq]
  apply Complex.ext he
  rw [him hP, him hQ]

/-- In the frozen central normal form, a one-positive obstruction whose
nonidentity active fibres are all incomplete contradicts UDP. -/
theorem no_normal_form_one_positive_of_incomplete_fibres {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (b₀ : PauliLabel 2 → CentralTwo → ℝ)
    (hmissing : ∀ x ≠ 0, ∃ w, b₀ (activePauliLabel x) w = 0)
    (hS : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S → b₀ (activePauliLabel x) w = 0)
    (htrace₀ : (activeCentralExpansion b₀).trace = 0)
    (hpos : positiveCount (expansion_hermitian b₀) = 1) :
    False := by
  classical
  obtain ⟨a, hzero, hneg⟩ := exists_centralShift_one_positive b₀ hpos
  let b := centralShift b₀ a
  let B (χ : CentralTwo) := physicalBlock χ (activeCentralExpansion b)
  let P := B 0
  let A (χ : NonzeroCentral) := -B χ
  have hA (χ : NonzeroCentral) : (A χ).PosSemidef := hneg χ
  have hP : P.IsHermitian := block_hermitian b 0
  have hzpos : positiveCount hP = 1 := hzero
  have hsumTrace : (∑ χ : NonzeroCentral, (A χ).trace.re) = P.trace.re := by
    have hsplit : (activeCentralExpansion b).trace = ∑ χ, (B χ).trace := by
      unfold Matrix.trace
      rw [← Equiv.sum_comp blockIndexEquiv, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have ht : (activeCentralExpansion b).trace = 0 :=
      (activeCentralExpansion_centralShift_trace b₀ a).trans htrace₀
    have hre := congrArg Complex.re (hsplit.symm.trans ht)
    rw [Complex.re_sum, Complex.zero_re, central_sum_split] at hre
    simp only [A, Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]
    linarith
  let z (x : ActiveFour) : CentralTwo := if h : x = 0 then 0 else (hmissing x h).choose
  have hz : z 0 = 0 := by simp [z]
  have hzmiss (x : ActiveFour) (hx : x ≠ 0) : b (activePauliLabel x) (z x) = 0 := by
    simp [b, centralShift, z, hx, (hmissing x hx).choose_spec]
  have hwalsh (x : ActiveFour) (w : CentralTwo) (hm : b (activePauliLabel x) w = 0) :
      activeCoefficient P x =
        ∑ χ : NonzeroCentral, centralCharacter w χ * activeCoefficient (A χ) x := by
    have hv := physicalBlock_walsh_missing b (activePauliLabel x) w hm
    rw [central_sum_split] at hv
    change centralCharacter w 0 * activeCoefficient P x +
      ∑ χ : NonzeroCentral, centralCharacter w χ * activeCoefficient (B χ) x = 0 at hv
    simp only [centralCharacter_zero, one_mul] at hv
    simp only [A, activeCoefficient, pauli_coefficient_neg, mul_neg, Finset.sum_neg_distrib]
    unfold activeCoefficient at hv
    exact eq_neg_of_add_eq_zero_left hv
  obtain ⟨hPpos,hrP,t,ht,hsum,hrA,htrA,hprop⟩ :=
    incomplete_fibre_block_saturation P hP hzpos A hA hsumTrace z hz (fun x hx => hwalsh x (z x) (hzmiss x hx))
  let C := {c : ActiveFour × CentralTwo // activeCentralLabel (activePauliLabel c.1) c.2 ∈ S}
  let sign (χ : NonzeroCentral) (c : C) :=
    centralCharacter (c.val.2 + z c.val.1) χ
  have hv (c : C) :
      activeCoefficient P c.val.1 -
        ∑ χ : NonzeroCentral, t χ * sign χ c * activeCoefficient P c.val.1 = 0 := by
    have hmiss : b (activePauliLabel c.val.1) c.val.2 = 0 := by
      simp [b, centralShift, hS c.val.1 c.val.2 c.property]
    have h := hwalsh c.val.1 c.val.2 hmiss
    rw [sub_eq_zero]
    conv_lhs => rw [h]
    apply Finset.sum_congr rfl
    intro χ _
    rw [hprop]
    simp only [sign, centralCharacter_add]
    ring
  obtain ⟨χ,htχ,hpoint⟩ := exists_point_mass_preserving_missing_coefficients t ht hsum sign
    (fun _ _ => centralCharacter_le_one _ _) (fun c => activeCoefficient P c.val.1) hv
  let Q := (↑((t χ)⁻¹ : ℝ) : ℂ) • A χ
  have hQ : Q.PosSemidef := (hA χ).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (ht χ)))
  have htrQ : Q.trace.re = P.trace.re := by
    unfold Q
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htrA, ← mul_assoc, inv_mul_cancel₀ htχ.ne', one_mul]
  have htrace : P.trace = Q.trace := trace_eq_of_re_eq hP hQ.isHermitian htrQ.symm
  have hQrank : Q.rank = 1 := by
    have hQle : Q.rank ≤ 1 := by
      have he : Q = ((↑((t χ)⁻¹ : ℝ) : ℂ) • (1 : RegisterMatrix 2)) * A χ := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [he]
      exact (Matrix.rank_mul_le_right _ _).trans (hrA χ)
    have hne : Q ≠ 0 := by
      intro heq
      rw [heq, Matrix.trace_zero] at htrace
      have hP0 := hPpos.trace_eq_zero_iff.mp htrace
      rw [hP0, Matrix.rank_zero] at hrP
      omega
    have hposrank : 0 < Q.rank := by
      rw [hQ.isHermitian.rank_eq_card_non_zero_eigs]
      apply Fintype.card_pos_iff.mpr
      by_contra! hz
      apply hne
      apply hQ.isHermitian.eigenvalues_eq_zero_iff.mp
      funext i
      by_contra! hi
      exact hz.false ⟨i,hi⟩
    omega
  have hQcoord (x : ActiveFour) : activeCoefficient Q x =
      centralCharacter (z x) χ * activeCoefficient P x := by
    unfold Q
    unfold activeCoefficient
    rw [pauli_coefficient_real_smul, show
      (observableCoordinate (A χ) (activePauliLabel x)).re =
        t χ * centralCharacter (z x) χ * (observableCoordinate P (activePauliLabel x)).re from hprop χ x,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ htχ.ne',
      one_mul]
  have hcoord (x : ActiveFour) (w : CentralTwo)
      (hm : activeCentralLabel (activePauliLabel x) w ∈ S) :
      activeCoefficient P x - centralCharacter w χ * activeCoefficient Q x = 0 := by
    rw [hQcoord, ← mul_assoc, ← centralCharacter_add]
    exact hpoint ⟨(x,w),hm⟩
  obtain ⟨hK,hr⟩ := twoPhysicalBlocks_mem_kernel χ P Q hPpos hQ htrace hrP hQrank hcoord
  exact (pauliUDP_iff_no_rank_two S).mp hUDP _ hK hr

end PauliTomography

#print axioms PauliTomography.no_normal_form_one_positive_of_incomplete_fibres
