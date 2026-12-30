import SingleActiveKernel
import SingleActiveClifford

open Matrix Finset Unitary
open scoped ComplexOrder

namespace PauliTomography

private theorem positive_index (B : CentralThree → RegisterMatrix 1)
    (hB : ∀ χ, (B χ).IsHermitian) (hp : ∑ χ, positiveCount (hB χ) = 1) :
    ∃ a, positiveCount (hB a) = 1 ∧ ∀ χ ≠ a, positiveCount (hB χ) = 0 := by
  classical
  let pos (χ : CentralThree) := positiveCount (hB χ)
  change (∑ χ, pos χ) = 1 at hp
  obtain ⟨a,ha⟩ : ∃ a : CentralThree, 0 < pos a := by
    by_contra! h
    have hz : ∑ χ, pos χ = 0 := Finset.sum_eq_zero fun χ _ => Nat.eq_zero_of_le_zero (h χ)
    omega
  have hpa : pos a = 1 := by
    have hle := Finset.single_le_sum (f := pos) (fun χ _ => Nat.zero_le (pos χ)) (Finset.mem_univ a)
    omega
  refine ⟨a,hpa, fun χ hχ => ?_⟩
  have hpair : pos a + pos χ ≤ ∑ ψ, pos ψ := by
    calc
      _ = ∑ ψ ∈ ({a,χ} : Finset CentralThree), pos ψ := by simp [Ne.symm hχ]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  change pos χ = 0
  omega

/-- For the fixed one-active physical form, the complete and incomplete
fibre arguments exclude any one-positive traceless kernel obstruction. -/
theorem no_single_active_obstruction {S : Set (PauliLabel 4)} (hUDP : pauliUDP S)
    (hform : ∀ q ∉ S, ∃ p z, singleActiveCentralLabel p z = q)
    (H : RegisterMatrix 4) (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1) :
    False := by
  classical
  let B₀ (χ : CentralThree) := singleActiveBlock χ H
  have hB₀ (χ : CentralThree) : (B₀ χ).IsHermitian := hH.1.submatrix _
  have he : H = singleActiveAssemble B₀ := singleActive_kernel_eq_assembled hH hform
  have hblockPos : ∑ χ, positiveCount (hB₀ χ) = 1 := by
    let hA : (singleActiveAssemble B₀).IsHermitian := singleActive_assemble_hermitian B₀ hB₀
    rw [← singleActive_positiveCount B₀ hB₀ hA]
    have ht {X Y : RegisterMatrix 4} (h : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
        positiveCount hX = positiveCount hY := by subst Y; rfl
    exact (ht he hH.1 hA).symm.trans hpos
  obtain ⟨a,ha,hnegative⟩ := positive_index B₀ hB₀ hblockPos
  let B (χ : CentralThree) := B₀ (a + χ)
  let P := B 0
  let A (χ : NonzeroThree) := -B χ
  have hBP : P = B₀ a := by simp [P,B]
  have hP : P.IsHermitian := hBP.symm ▸ hB₀ a
  have hp : positiveCount hP = 1 := by
    have ht {X Y : RegisterMatrix 1} (h : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
        positiveCount hX = positiveCount hY := by subst Y; rfl
    exact (ht hBP hP (hB₀ a)).trans ha
  have hA (χ : NonzeroThree) : (A χ).PosSemidef :=
    neg_psd_of_single_active_no_positive (hB₀ (a + χ))
      (hnegative _ (fun h => χ.property (add_left_cancel (h.trans (add_zero a).symm))))
  have htrace : (∑ χ : NonzeroThree, (A χ).trace.re) = P.trace.re := by
    have h : (∑ χ, (B χ).trace) = 0 := by
      unfold B
      rw [show (∑ χ, (B₀ (a + χ)).trace) = ∑ χ, (B₀ χ).trace from
        Equiv.sum_comp (Equiv.addLeft a) (fun χ => (B₀ χ).trace), ← singleActive_trace, ← he]
      exact hH.2.1
    have hre := congrArg Complex.re h
    rw [Complex.re_sum, Complex.zero_re, centralThree_split] at hre
    simp only [A, Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]
    exact (eq_neg_of_add_eq_zero_left hre).symm
  have hsum (p : PauliLabel 1) (w : CentralThree) (hw : singleActiveCentralLabel p w ∈ S) :
      ∑ χ, binaryWalsh w χ * singleCoefficient (B χ) p = 0 := by
    have h := singleActive_coefficients_of_kernel hH hform p w hw
    change (∑ χ, binaryWalsh w χ * singleCoefficient (B₀ χ) p) = 0 at h
    rw [← Equiv.sum_comp (Equiv.addLeft a)] at h
    change (∑ χ, binaryWalsh w (a + χ) * singleCoefficient (B₀ (a + χ)) p) = 0 at h
    simp only [binaryWalsh_add_block] at h
    simp only [mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (fun hz => by nlinarith [binaryWalsh_sq w a])
  have hwalsh (p : PauliLabel 1) (w : CentralThree) (hw : singleActiveCentralLabel p w ∈ S) :
      singleCoefficient P p = ∑ χ : NonzeroThree, binaryWalsh w χ * singleCoefficient (A χ) p := by
    have h := hsum p w hw
    rw [centralThree_split] at h
    simp only [binaryWalsh_zero_block, one_mul] at h
    simp only [A, singleCoefficient_neg, mul_neg, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h
  let z (p : PauliLabel 1) : CentralThree :=
    if h : p = 0 then 0 else (singleActive_no_complete_nonidentity hUDP p h).choose
  have hz : z 0 = 0 := by simp [z]
  have hmiss (p : PauliLabel 1) (hp : p ≠ 0) : singleActiveCentralLabel p (z p) ∈ S := by
    simp only [z, dite_eq_right hp]
    exact (singleActive_no_complete_nonidentity hUDP p hp).choose_spec
  obtain ⟨hPSD,hrP,t,ht,htsum,hrA,htrA,hprop⟩ :=
    single_active_saturation P hP hp A hA htrace z hz (fun p hp => hwalsh p (z p) (hmiss p hp))
  let C := {c : PauliLabel 1 × CentralThree // singleActiveCentralLabel c.1 c.2 ∈ S}
  let sign (χ : NonzeroThree) (c : C) := binaryWalsh (c.val.2 + z c.val.1) χ
  have hv (c : C) :
      singleCoefficient P c.val.1 - ∑ χ : NonzeroThree, t χ * sign χ c * singleCoefficient P c.val.1 = 0 := by
    rw [sub_eq_zero]
    conv_lhs => rw [hwalsh _ _ c.property]
    apply Finset.sum_congr rfl
    intro χ _
    rw [hprop]
    simp only [sign,binaryWalsh_add_frequency]
    ring
  obtain ⟨χ,hχ,hpoint⟩ := exists_point_mass_preserving_missing_coefficients t ht htsum sign
    (fun _ _ => binaryWalsh_le_one _ _) (fun c => singleCoefficient P c.val.1) hv
  let Q := (↑((t χ)⁻¹ : ℝ) : ℂ) • A χ
  have hQ : Q.PosSemidef := (hA χ).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (ht χ)))
  have htrQ : Q.trace.re = P.trace.re := by
    unfold Q
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [htrA, ← mul_assoc, inv_mul_cancel₀ hχ.ne', one_mul]
  have htr : P.trace = Q.trace := single_trace_eq_of_re_eq hP hQ.isHermitian htrQ.symm
  have hrQ : Q.rank = 1 := by
    have hQle : Q.rank ≤ 1 := by
      have he : Q = ((↑((t χ)⁻¹ : ℝ) : ℂ) • (1 : RegisterMatrix 1)) * A χ := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [he]
      exact (Matrix.rank_mul_le_right _ _).trans (hrA χ)
    have hne : Q ≠ 0 := by
      intro hz
      rw [hz, Matrix.trace_zero] at htr
      have hP0 := hPSD.trace_eq_zero_iff.mp htr
      rw [hP0, Matrix.rank_zero] at hrP
      omega
    have hpos : 0 < Q.rank := by
      rw [hQ.isHermitian.rank_eq_card_non_zero_eigs]
      apply Fintype.card_pos_iff.mpr
      by_contra! hz
      apply hne
      apply hQ.isHermitian.eigenvalues_eq_zero_iff.mp
      funext i
      by_contra! hi
      exact hz.false ⟨i,hi⟩
    omega
  have hcoeff (p : PauliLabel 1) : singleCoefficient Q p = binaryWalsh (z p) χ * singleCoefficient P p := by
    unfold Q
    rw [singleCoefficient_smul,hprop,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hχ.ne',one_mul]
  let G (ψ : CentralThree) := if ψ = 0 then P else if ψ = χ.val then -Q else 0
  have hG (ψ : CentralThree) : (G ψ).IsHermitian := by
    by_cases h0 : ψ = 0
    · simp [G,h0,hP]
    · by_cases he : ψ = χ.val
      · simp [G,he,χ.property,hQ.isHermitian.neg]
      · simp only [G,ite_eq_right h0,ite_eq_right he]
        exact (Matrix.PosSemidef.zero : (0 : RegisterMatrix 1).PosSemidef).isHermitian
  have hGtr := singleActive_pair_rank_trace χ χ.property P Q hP hQ.isHermitian hrP hrQ htr
  change (singleActiveAssemble G).IsHermitian ∧ (singleActiveAssemble G).trace = 0 ∧
    (singleActiveAssemble G).rank = 2 at hGtr
  apply (pauliUDP_iff_no_rank_two S).mp hUDP _
    (singleActive_kernel_of_coefficients G hG hGtr.2.1 ?_) hGtr.2.2
  intro p w hw
  have hz (ψ : CentralThree) :
      binaryWalsh w ψ * singleCoefficient (G ψ) p =
        (if ψ = 0 then singleCoefficient P p else 0) +
          (if ψ = χ.val then -(binaryWalsh w χ * singleCoefficient Q p) else 0) := by
    have h0 : singleCoefficient (0 : RegisterMatrix 1) p = 0 := by simp [singleCoefficient,observableCoordinate]
    by_cases he : ψ = 0
    · subst ψ
      simp [G,binaryWalsh_zero_block,Ne.symm χ.property]
    · by_cases he' : ψ = χ.val
      · subst ψ
        simp [G,χ.property,singleCoefficient_neg]
      · simp [G,he,he',h0]
  simp_rw [hz,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hcoeff,← mul_assoc,← binaryWalsh_add_frequency,← sub_eq_add_neg]
  exact hpoint ⟨(p,w),hw⟩

end PauliTomography

#print axioms PauliTomography.no_single_active_obstruction
