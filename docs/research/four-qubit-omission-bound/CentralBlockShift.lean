import CentralBlockInertia

open Matrix
open scoped ComplexOrder

namespace PauliTomography

private theorem centralCharacter_symm (a b : CentralTwo) :
    centralCharacter a b = centralCharacter b a := by
  simp only [centralCharacter, mul_comm (a 0) (b 0), mul_comm (a 1) (b 1)]

private theorem centralCharacter_add_right (z a b : CentralTwo) :
    centralCharacter z (a + b) = centralCharacter z a * centralCharacter z b := by
  calc
    _ = centralCharacter (a + b) z := centralCharacter_symm _ _
    _ = centralCharacter a z * centralCharacter b z := centralCharacter_add _ _ _
    _ = _ := congrArg₂ (· * ·) (centralCharacter_symm _ _) (centralCharacter_symm _ _)

/-- Modulate the central frequencies to move a fixed block to zero. -/
noncomputable def centralShift (b : PauliLabel 2 → CentralTwo → ℝ) (a : CentralTwo) :
    PauliLabel 2 → CentralTwo → ℝ :=
  fun p z => centralCharacter z a * b p z

theorem expansion_hermitian (b : PauliLabel 2 → CentralTwo → ℝ) :
    (activeCentralExpansion b).IsHermitian := by
  change (activeCentralExpansion b)ᴴ = activeCentralExpansion b
  unfold activeCentralExpansion
  simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    fun p z => (observable_isHermitian (activeCentralLabel p z)).eq]

theorem block_hermitian (b : PauliLabel 2 → CentralTwo → ℝ) (χ : CentralTwo) :
    (physicalBlock χ (activeCentralExpansion b)).IsHermitian :=
  (expansion_hermitian b).submatrix _

private theorem eq_of_block_real_coordinates (P Q : RegisterMatrix 2)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (he : ∀ p, (observableCoordinate P p).re = (observableCoordinate Q p).re) :
    P = Q := by
  have hc (p : PauliLabel 2) : observableCoordinate P p = observableCoordinate Q p := by
    rw [← observableCoordinate_ofReal hP, ← observableCoordinate_ofReal hQ, he p]
  rw [eq_sum_observableCoordinate (pauliTraceOrthogonal 2) P,
    eq_sum_observableCoordinate (pauliTraceOrthogonal 2) Q]
  simp only [hc]

/-- Central modulation permutes the actual physical blocks. -/
theorem physicalBlock_centralShift (b : PauliLabel 2 → CentralTwo → ℝ) (a χ : CentralTwo) :
    physicalBlock χ (activeCentralExpansion (centralShift b a)) =
      physicalBlock (a + χ) (activeCentralExpansion b) := by
  apply eq_of_block_real_coordinates _ _ (block_hermitian _ _) (block_hermitian _ _)
  intro p
  rw [physicalBlock_coordinate, physicalBlock_coordinate]
  simp only [centralShift, centralCharacter_add_right]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Central modulation preserves the full trace and every coefficient zero. -/
theorem activeCentralExpansion_centralShift_trace (b : PauliLabel 2 → CentralTwo → ℝ)
    (a : CentralTwo) : (activeCentralExpansion (centralShift b a)).trace =
      (activeCentralExpansion b).trace := by
  classical
  have htrace (c : PauliLabel 2 → CentralTwo → ℝ) :
      (activeCentralExpansion c).trace = ∑ χ, (physicalBlock χ (activeCentralExpansion c)).trace := by
    unfold Matrix.trace
    rw [← Equiv.sum_comp blockIndexEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [htrace, htrace]
  simp_rw [physicalBlock_centralShift]
  exact Equiv.sum_comp (Equiv.addLeft a) (fun χ => (physicalBlock χ (activeCentralExpansion b)).trace)

/-- Move the unique positive eigenvalue to the zero central index. -/
theorem exists_centralShift_one_positive (b : PauliLabel 2 → CentralTwo → ℝ)
    (hpos : positiveCount (expansion_hermitian b) = 1) :
    ∃ a : CentralTwo, positiveCount (block_hermitian (centralShift b a) 0) = 1 ∧
      ∀ χ : {χ : CentralTwo // χ ≠ 0}, (-physicalBlock χ (activeCentralExpansion (centralShift b a))).PosSemidef := by
  classical
  let B (χ : CentralTwo) := physicalBlock χ (activeCentralExpansion b)
  let p (χ : CentralTwo) := positiveCount (block_hermitian b χ)
  have hsum : (∑ χ, p χ) = 1 := by
    have he := activeCentralExpansion_eq_blockDiagonal b
    have hBD : ((Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).IsHermitian :=
      he ▸ expansion_hermitian b
    have h := positiveCount_physical_block_diagonal B (block_hermitian b) hBD
    rw [← h]
    have hshift {X Y : RegisterMatrix 4} (heq : X = Y)
        (hX : X.IsHermitian) (hY : Y.IsHermitian) :
        positiveCount hX = positiveCount hY := by subst Y; rfl
    exact (hshift he (expansion_hermitian b) hBD).symm.trans hpos
  obtain ⟨a,ha⟩ : ∃ a : CentralTwo, 0 < p a := by
    by_contra! h
    have hz : ∑ χ, p χ = 0 := Finset.sum_eq_zero fun χ _ => Nat.eq_zero_of_le_zero (h χ)
    omega
  have hp (χ : CentralTwo) (hχ : χ ≠ a) : p χ = 0 := by
    have hpair : p a + p χ ≤ ∑ ψ, p ψ := by
      calc
        _ = ∑ ψ ∈ ({a,χ} : Finset CentralTwo), p ψ := by simp [Ne.symm hχ]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hpa : p a = 1 := by
    have hle := Finset.single_le_sum (f := p) (fun χ _ => Nat.zero_le (p χ)) (Finset.mem_univ a)
    omega
  refine ⟨a, ?_, ?_⟩
  · have he : physicalBlock 0 (activeCentralExpansion (centralShift b a)) = B a := by
      rw [physicalBlock_centralShift, add_zero]
    have hshift {X Y : RegisterMatrix 2} (heq : X = Y)
        (hX : X.IsHermitian) (hY : Y.IsHermitian) :
        positiveCount hX = positiveCount hY := by subst Y; rfl
    exact (hshift he (block_hermitian _ _) (block_hermitian b a)).trans hpa
  · intro χ
    rw [physicalBlock_centralShift]
    apply neg_psd_of_positiveCount_zero (block_hermitian b (a + χ))
    apply hp
    intro hh
    exact χ.property (add_left_cancel (hh.trans (add_zero a).symm))

end PauliTomography

#print axioms PauliTomography.physicalBlock_centralShift
#print axioms PauliTomography.activeCentralExpansion_centralShift_trace
#print axioms PauliTomography.exists_centralShift_one_positive
