import ThreeActiveFrequencyAggregate
import Mathlib.LinearAlgebra.BilinearForm.Properties

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem three_active_expansion_local (b : PauliLabel 3 → Fin 2 → ℝ) :
    (∑ p, ∑ z, (b p z : ℂ) • pauliObservable (threeActiveCentralLabel p z)) =
      threeActiveAssembly (threeActiveBlock b) := by
  classical
  ext i j
  obtain ⟨⟨i,χ⟩,rfl⟩ := threeActiveRegisterIndex.surjective i
  obtain ⟨⟨j,ψ⟩,rfl⟩ := threeActiveRegisterIndex.surjective j
  simp only [threeActiveAssembly,Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.blockDiagonal_apply',
    Matrix.sum_apply,Matrix.smul_apply,three_observable_entries,smul_eq_mul]
  by_cases h : χ = ψ
  · subst ψ
    simp only [ite_true,threeActiveBlock,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Fin.sum_univ_two,threeActiveCoefficient,Complex.ofReal_add,Complex.ofReal_mul]
    norm_num
    ring
  · simp [h]

private theorem exists_three_active_pauli_character (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2) :
    ∃ U : RegisterMatrix 3, U.IsHermitian ∧ U*U = 1 ∧ ∀ p,
      U * pauliObservable p * U = (threeCentralSign (selectedCentralBit L p) : ℂ) • pauliObservable p := by
  let F := pauliBilinForm 3
  let u := (F.toDual (pauliBilinForm_nondegenerate 3)).symm L
  let q := (frozenBinaryEquiv 3).symm u
  let U := pauliObservable q
  have hU : U*U = 1 := frozen_observable_square q
  refine ⟨U,observable_isHermitian q,hU,?_⟩
  intro p
  have hL : frozenBinaryPairing (frozenBinaryEquiv 3 q) (frozenBinaryEquiv 3 p) =
      L (frozenBinaryEquiv 3 p) := by
    rw [show frozenBinaryEquiv 3 q = u from (frozenBinaryEquiv 3).apply_symm_apply u]
    exact LinearMap.BilinForm.apply_toDual_symm_apply (B := F) (hB := pauliBilinForm_nondegenerate 3) L _
  have hsign : pauliProductSign q p = (threeCentralSign (selectedCentralBit L p) : ℂ) := by
    rw [frozenBinaryPairing_sign,hL]
    by_cases hh : L (frozenBinaryEquiv 3 p) = 0 <;> simp [selectedCentralBit,threeCentralSign,hh]
  change (pauliObservable q * pauliObservable p) * pauliObservable q = _
  rw [observable_swap,hsign,Matrix.smul_mul,Matrix.mul_assoc,hU,Matrix.mul_one]

private theorem three_active_unselected_cancel (b : PauliLabel 3 → Fin 2 → ℝ)
    (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2) (χ ψ : Fin 2) (hχψ : χ ≠ ψ) (p : PauliLabel 3)
    (hp : b p (selectedCentralBit L p) = 0) :
    threeActiveCoefficient b χ p + threeCentralSign (selectedCentralBit L p) * threeActiveCoefficient b ψ p = 0 := by
  generalize hz : selectedCentralBit L p = z at hp ⊢
  clear hz
  fin_cases χ <;> fin_cases ψ <;> (try contradiction) <;> fin_cases z <;>
    norm_num [threeActiveCoefficient,threeCentralSign] at hp ⊢ <;> linarith

private theorem active_conjugation_trace (U A : RegisterMatrix 3) (hU : U*U = 1) :
    (U*A*U).trace = A.trace := by
  rw [Matrix.trace_mul_cycle,hU,Matrix.one_mul]

private theorem rank_active_conjugate (U A : RegisterMatrix 3) (hU : U*U = 1) :
    (U*A*U).rank = A.rank := by
  have h : IsUnit U := ⟨⟨U,U,hU,hU⟩,rfl⟩
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu]

private theorem rank_three_active_neg (A : RegisterMatrix 3) : (-A).rank = A.rank := by
  rw [show -A = (-1 : RegisterMatrix 3)*A by rw [neg_mul,Matrix.one_mul],
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one.neg : IsUnit (-1 : RegisterMatrix 3)))]

private theorem three_active_selected_expansion (b : PauliLabel 3 → Fin 2 → ℝ)
    (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2) (χ ψ : Fin 2) (U : RegisterMatrix 3)
    (hU : ∀ p, U * pauliObservable p * U = (threeCentralSign (selectedCentralBit L p) : ℂ) • pauliObservable p) :
    let a (p : PauliLabel 3) := threeActiveCoefficient b χ p +
      threeCentralSign (selectedCentralBit L p) * threeActiveCoefficient b ψ p
    threeActiveBlock b χ + U * threeActiveBlock b ψ * U = ∑ p, (a p : ℂ) • pauliObservable p := by
  unfold threeActiveBlock
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hU, smul_smul,
    Complex.ofReal_add, Complex.ofReal_mul, add_smul, Finset.sum_add_distrib, mul_comm]

/-- Any linear Pauli character gives a nonzero, traceless, one-positive
active aggregate whenever the four-qubit block matrix is traceless,
has one positive eigenvalue and rank strictly greater than two. -/
theorem three_active_frequency_aggregate_with_coordinates {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1) (hR : 2 < H.rank)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2) :
    ∃ (A : RegisterMatrix 3) (hA : A.IsHermitian), A.trace = 0 ∧ positiveCount hA = 1 ∧
      ∃ a : PauliLabel 3 → ℝ, (A = ∑ p ∈ threeActiveFrequencySupport S L, (a p : ℂ) • pauliObservable p) ∧
        (∀ p, a p = 0 ↔ (observableCoordinate H (threeActiveCentralLabel p (selectedCentralBit L p))).re = 0) := by
  classical
  obtain ⟨b,hEq,hS⟩ := three_active_kernel_eq_assembly hH hform
  let B := threeActiveBlock b
  let hB := threeActiveBlock_hermitian b
  have hh : (threeActiveAssembly B).IsHermitian := hEq ▸ hH.1
  have hpos' : positiveCount hh = 1 := by cases hEq; exact hpos
  have ht := hH.2.1
  rw [hEq,threeActiveAssembly_trace,Fin.sum_univ_two] at ht
  change (B 0).trace + (B 1).trace = 0 at ht
  have hsum := positiveCount_reindexed_blockDiagonal threeActiveRegisterIndex B hB hh
  change positiveCount hh = ∑ χ, positiveCount (hB χ) at hsum
  rw [hpos',Fin.sum_univ_two] at hsum
  have hr := rank_reindexed_hermitian_blocks threeActiveRegisterIndex B hB hh
  change (threeActiveAssembly B).rank = _ at hr
  rw [← hEq,Fin.sum_univ_two] at hr
  obtain ⟨U,hU,hU2,hchar⟩ := exists_three_active_pauli_character L
  have h_id : b 0 0 = 0 := by
    have h := ht
    change (threeActiveBlock b 0).trace + (threeActiveBlock b 1).trace = 0 at h
    rw [threeActiveBlock_trace,threeActiveBlock_trace] at h
    have he := congrArg Complex.re h
    norm_num [threeActiveCoefficient,threeCentralSign,Complex.mul_re] at he
    linarith
  have hz0 : selectedCentralBit L (0 : PauliLabel 3) = 0 := by
    unfold selectedCentralBit
    rw [show frozenBinaryEquiv 3 (0 : PauliLabel 3) = 0 from rfl,map_zero,ite_eq_left rfl]
  have localAggregate (χ ψ : Fin 2) (hχψ : χ ≠ ψ) (hχ : positiveCount (hB χ) = 1)
      (hψ : positiveCount (hB ψ) = 0) (ht' : (B χ).trace + (B ψ).trace = 0)
      (hr' : H.rank = (B χ).rank + (B ψ).rank) :
      ∃ (A : RegisterMatrix 3) (hA : A.IsHermitian), A.trace = 0 ∧ positiveCount hA = 1 ∧
        ∃ a : PauliLabel 3 → ℝ, (A = ∑ p ∈ threeActiveFrequencySupport S L, (a p : ℂ) • pauliObservable p) ∧
        (∀ p, a p = 0 ↔ (observableCoordinate H (threeActiveCentralLabel p (selectedCentralBit L p))).re = 0) := by
    let A := B χ + U * B ψ * U
    have hC : (U * B ψ * U).IsHermitian := by
      change (U * B ψ * U)ᴴ = U * B ψ * U
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hU.eq,(hB ψ).eq,Matrix.mul_assoc]
    have hA : A.IsHermitian := (hB χ).add hC
    have htA : A.trace = 0 := by
      unfold A
      rw [Matrix.trace_add,active_conjugation_trace U (B ψ) hU2,ht']
    have hM : (-B ψ).PosSemidef := neg_psd_of_positiveCount_zero (hB ψ) hψ
    have hN : (U * (-B ψ) * U).PosSemidef := by
      simpa only [hU.eq] using hM.mul_mul_conjTranspose_same U
    have hneg : U * (-B ψ) * U = -(U * B ψ * U) := by rw [Matrix.mul_neg,Matrix.neg_mul]
    obtain ⟨P,N,hP,hN',hPr,hsplit⟩ := exists_psd_parts_of_block (hB χ)
    change B χ = P - N at hsplit
    have hle : positiveCount hA ≤ 1 := by
      have he : A = P - (N + U * (-B ψ) * U) := by unfold A; rw [hneg,hsplit]; abel
      let hNs := hN'.add hN
      have hpc : positiveCount hA = positiveCount (hP.isHermitian.sub hNs.isHermitian) := by
        have hp {X Y : RegisterMatrix 3} (h : X = Y) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
            positiveCount hx = positiveCount hy := by cases h; rfl
        exact hp he hA _
      rw [hpc,← hχ,← hPr]
      exact (inertia_le_ranks_of_sub hP hNs).1
    have hn : A ≠ 0 := by
      intro he
      have hBχ : B χ = U * (-B ψ) * U := by
        rw [hneg]
        exact eq_neg_of_add_eq_zero_left he
      have hPSDχ : (B χ).PosSemidef := hBχ ▸ hN
      have hNeg : negativeCount (hB χ) = 0 := by
        unfold negativeCount
        apply Fintype.card_eq_zero_iff.mpr
        exact ⟨fun j => (not_lt_of_ge (hPSDχ.eigenvalues_nonneg j.val)) j.property⟩
      have hrχ := rank_eq_positiveCount_add_negativeCount (hB χ)
      change (B χ).rank = positiveCount (hB χ) + negativeCount (hB χ) at hrχ
      have hrψ : (B χ).rank = (B ψ).rank := by
        rw [hBχ,rank_active_conjugate _ _ hU2,rank_three_active_neg]
      omega
    have hp := (positive_negative_counts_pos hA htA hn).1
    let a (p : PauliLabel 3) := threeActiveCoefficient b χ p +
      threeCentralSign (selectedCentralBit L p) * threeActiveCoefficient b ψ p
    refine ⟨A,hA,htA,by omega,a,?_,?_⟩
    swap
    · intro p
      have hcoord (z : Fin 2) : (observableCoordinate H (threeActiveCentralLabel p z)).re = b p z := by
        have ho : ∀ q : PauliLabel 3 × Fin 2,
            (pauliObservable (threeActiveCentralLabel p z) * pauliObservable (threeActiveCentralLabel q.1 q.2)).trace =
              if (p,z) = q then (2 : ℂ)^4 else 0 := by
          intro q
          rw [pauliTraceOrthogonal 4]
          congr 1
          exact propext (threeActiveCentralLabel_injective.eq_iff (a := (p,z)) (b := q))
        rw [hEq,← three_active_expansion_local]
        unfold observableCoordinate
        rw [← (Fintype.sum_prod_type (fun q : PauliLabel 3 × Fin 2 => (b q.1 q.2 : ℂ) • pauliObservable (threeActiveCentralLabel q.1 q.2)))]
        simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ho]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [mul_div_cancel_right₀ _ (show (2 : ℂ)^4 ≠ 0 by norm_num), Complex.ofReal_re]
      rw [hcoord]
      generalize hz : selectedCentralBit L p = d
      unfold a
      rw [hz]
      clear hz
      fin_cases χ <;> fin_cases ψ <;> (try contradiction) <;> fin_cases d <;>
        norm_num [threeActiveCoefficient, threeCentralSign] <;> constructor <;> intro h <;> linarith
    have he : A = ∑ p, (a p : ℂ) • pauliObservable p := three_active_selected_expansion b L χ ψ U hchar
    rw [he]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    have hterm : b p (selectedCentralBit L p) = 0 := by
      by_cases hp0 : p = 0
      · rwa [hp0,hz0]
      · exact hS p _ (by
          by_contra hn
          exact hp (Finset.mem_filter.mpr ⟨mem_univ _,hp0,hn⟩))
    rw [show a p = 0 from three_active_unselected_cancel b L χ ψ hχψ p hterm,Complex.ofReal_zero,zero_smul]
  by_cases h0 : positiveCount (hB 0) = 1
  · exact localAggregate 0 1 (by decide) h0 (by omega) ht hr
  · rw [add_comm] at ht hr
    exact localAggregate 1 0 (by decide) (by omega) (by omega) ht hr

end PauliTomography

#print axioms PauliTomography.three_active_frequency_aggregate_with_coordinates
