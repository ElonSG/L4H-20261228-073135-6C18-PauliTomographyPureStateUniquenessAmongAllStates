import ThreeActivePhysicalBlocks
import FourCommutingPaulis

open Matrix Finset

namespace PauliTomography

theorem threeActiveAssembly_trace (B : Fin 2 → RegisterMatrix 3) :
    (threeActiveAssembly B).trace = ∑ χ, (B χ).trace := by
  unfold Matrix.trace
  rw [← Equiv.sum_comp threeActiveRegisterIndex,Fintype.sum_prod_type,Finset.sum_comm]
  simp [Matrix.diag,threeActiveAssembly]

private theorem pauli_trace_identity_indicator {n : ℕ} (p : PauliLabel n) :
    (pauliObservable p).trace = if p = 0 then (2 : ℂ)^n else 0 := by
  have h := pauliTraceOrthogonal n (0 : PauliLabel n) p
  rw [show pauliObservable (0 : PauliLabel n) = 1 from pauliObservable_identity,Matrix.one_mul] at h
  simpa only [eq_comm] using h

theorem threeActiveBlock_trace (b : PauliLabel 3 → Fin 2 → ℝ) (χ : Fin 2) :
    (threeActiveBlock b χ).trace = (threeActiveCoefficient b χ 0 : ℂ) * 8 := by
  classical
  unfold threeActiveBlock
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,pauli_trace_identity_indicator,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  norm_num

noncomputable def threeActiveComplete (S : Set (PauliLabel 4)) : Finset (PauliLabel 3) := by
  classical
  exact univ.filter (fun p => p ≠ 0 ∧ ∀ z, threeActiveCentralLabel p z ∉ S)

@[simp] theorem threeActiveComplete_mem {S : Set (PauliLabel 4)} {p : PauliLabel 3} :
    p ∈ threeActiveComplete S ↔ p ≠ 0 ∧ ∀ z, threeActiveCentralLabel p z ∉ S := by
  classical
  simp [threeActiveComplete]

private theorem vanish_either_coefficient_if_traceless_other
    (b : PauliLabel 3 → Fin 2 → ℝ) (χ : Fin 2) (p : PauliLabel 3)
    (hzero : threeActiveBlock b χ = 0) (z : Fin 2) (hz : b p z = 0) :
    ∀ ψ, threeActiveCoefficient b ψ p = 0 := by
  have h := threeActiveBlock_coefficient b χ p
  rw [hzero] at h
  have he : threeActiveCoefficient b χ p = 0 := by simpa [observableCoordinate] using h.symm
  fin_cases χ <;> fin_cases z <;> intro ψ <;> fin_cases ψ <;>
    norm_num [threeActiveCoefficient,threeCentralSign] at he hz ⊢ <;> linarith

/-- If the physical central Z is measured, a one-positive kernel matrix
has exactly one nonzero block, with unchanged rank and all its active
coefficients supported on complete nonidentity fibres. -/
theorem three_active_retained_centre_one_block {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcentre : threeActiveCentralLabel 0 1 ∈ S) :
    ∃ (A : RegisterMatrix 3) (hA : A.IsHermitian), A.trace = 0 ∧ positiveCount hA = 1 ∧
      A.rank = H.rank ∧ ∃ a : PauliLabel 3 → ℝ,
        A = ∑ p ∈ threeActiveComplete S, (a p : ℂ) • pauliObservable p := by
  classical
  obtain ⟨b,hEq,hb⟩ := three_active_kernel_eq_assembly hH hform
  let B := threeActiveBlock b
  let hB := threeActiveBlock_hermitian b
  have hCentre : b 0 1 = 0 := hb 0 1 hcentre
  have hTr (χ : Fin 2) : (B χ).trace = (b 0 0 : ℂ) * 8 := by
    rw [show B = threeActiveBlock b from rfl,threeActiveBlock_trace]
    simp [threeActiveCoefficient,hCentre]
  have ht := hH.2.1
  rw [hEq,threeActiveAssembly_trace,Fin.sum_univ_two,hTr 0,hTr 1] at ht
  have hI₀ : b 0 0 = 0 := by
    have h := congrArg Complex.re ht
    norm_num [Complex.mul_re] at h
    linarith
  have htrace (χ : Fin 2) : (B χ).trace = 0 := by rw [hTr,hI₀]; norm_num
  have hh : (threeActiveAssembly B).IsHermitian := hEq ▸ hH.1
  have hpos' : positiveCount hh = 1 := by cases hEq; exact hpos
  have hs := positiveCount_reindexed_blockDiagonal threeActiveRegisterIndex B hB hh
  change positiveCount hh = ∑ χ, positiveCount (hB χ) at hs
  rw [hpos',Fin.sum_univ_two] at hs
  have hr := rank_reindexed_hermitian_blocks threeActiveRegisterIndex B hB hh
  change (threeActiveAssembly B).rank = _ at hr
  rw [← hEq,Fin.sum_univ_two] at hr
  have hzero (χ : Fin 2) (h : positiveCount (hB χ) = 0) : B χ = 0 := by
    by_contra hn
    have hp := (positive_negative_counts_pos (hB χ) (htrace χ) hn).1
    omega
  have output (χ ψ : Fin 2) (hχ : positiveCount (hB χ) = 1) (hψ : B ψ = 0)
      (hR : (B χ).rank = H.rank) :
      ∃ (A : RegisterMatrix 3) (hA : A.IsHermitian), A.trace = 0 ∧ positiveCount hA = 1 ∧
        A.rank = H.rank ∧ ∃ a : PauliLabel 3 → ℝ,
          A = ∑ p ∈ threeActiveComplete S, (a p : ℂ) • pauliObservable p := by
    refine ⟨B χ,hB χ,htrace χ,hχ,hR,threeActiveCoefficient b χ,?_⟩
    apply threeActiveBlock_restrict_support
    intro p hp
    by_cases hp0 : p = 0
    · rw [hp0]
      simp [threeActiveCoefficient,hI₀,hCentre]
    · obtain ⟨z,hz⟩ : ∃ z, threeActiveCentralLabel p z ∈ S := by
        by_contra! h
        exact hp (threeActiveComplete_mem.mpr ⟨hp0,h⟩)
      exact vanish_either_coefficient_if_traceless_other b ψ p hψ z (hb p z hz) χ
  by_cases h0 : positiveCount (hB 0) = 0
  · have hz := hzero 0 h0
    rw [hz,Matrix.rank_zero,zero_add] at hr
    exact output 1 0 (by omega) hz hr.symm
  · have hz := hzero 1 (by omega)
    rw [hz,Matrix.rank_zero,add_zero] at hr
    exact output 0 1 (by omega) hz hr.symm

end PauliTomography

#print axioms PauliTomography.three_active_retained_centre_one_block
