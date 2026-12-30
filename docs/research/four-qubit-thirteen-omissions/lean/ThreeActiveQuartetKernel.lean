import ThreeActiveQuartetProjector

open Matrix Finset

namespace PauliTomography

private noncomputable def threeActiveLiftZero (A : RegisterMatrix 3) : RegisterMatrix 4 :=
  threeActiveAssembly (fun χ => if χ = 0 then A else 0)

private theorem threeActiveLiftZero_apply (A : RegisterMatrix 3) (i j : QubitIndex 3) (χ ψ : Fin 2) :
    threeActiveLiftZero A (threeActiveRegisterIndex (i,χ)) (threeActiveRegisterIndex (j,ψ)) =
      if χ = ψ ∧ χ = 0 then A i j else 0 := by
  simp only [threeActiveLiftZero,threeActiveAssembly,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply']
  by_cases h : χ = ψ
  · subst ψ
    by_cases hχ : χ = 0 <;> simp [hχ]
  · simp [h]

private theorem threeActiveLiftZero_observable (p : PauliLabel 3) :
    threeActiveLiftZero (pauliObservable p) = (1 / 2 : ℂ) •
      (pauliObservable (threeActiveCentralLabel p 0) + pauliObservable (threeActiveCentralLabel p 1)) := by
  ext u v
  obtain ⟨⟨i,χ⟩,rfl⟩ := threeActiveRegisterIndex.surjective u
  obtain ⟨⟨j,ψ⟩,rfl⟩ := threeActiveRegisterIndex.surjective v
  rw [threeActiveLiftZero_apply]
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,three_observable_entries]
  fin_cases χ <;> fin_cases ψ <;> norm_num [threeCentralSign]
  ring

private theorem threeActiveLiftZero_add (A B : RegisterMatrix 3) :
    threeActiveLiftZero (A+B) = threeActiveLiftZero A + threeActiveLiftZero B := by
  ext u v
  obtain ⟨⟨i,χ⟩,rfl⟩ := threeActiveRegisterIndex.surjective u
  obtain ⟨⟨j,ψ⟩,rfl⟩ := threeActiveRegisterIndex.surjective v
  simp only [threeActiveLiftZero_apply,Matrix.add_apply]
  split <;> simp_all

private theorem threeActiveLiftZero_smul (c : ℂ) (A : RegisterMatrix 3) :
    threeActiveLiftZero (c • A) = c • threeActiveLiftZero A := by
  ext u v
  obtain ⟨⟨i,χ⟩,rfl⟩ := threeActiveRegisterIndex.surjective u
  obtain ⟨⟨j,ψ⟩,rfl⟩ := threeActiveRegisterIndex.surjective v
  simp only [threeActiveLiftZero_apply,Matrix.smul_apply]
  split <;> simp_all

private theorem three_pairing_zero_of_complete {S : Set (PauliLabel 4)} {p : PauliLabel 3}
    (hp : p ∈ threeActiveComplete S) {q : PauliLabel 4} (hq : q ∈ S) :
    (pauliObservable q * threeActiveLiftZero (pauliObservable p)).trace = 0 := by
  have h0 : q ≠ threeActiveCentralLabel p 0 := fun h => (threeActiveComplete_mem.mp hp).2 0 (h ▸ hq)
  have h1 : q ≠ threeActiveCentralLabel p 1 := fun h => (threeActiveComplete_mem.mp hp).2 1 (h ▸ hq)
  rw [threeActiveLiftZero_observable,Matrix.mul_smul,Matrix.mul_add,Matrix.trace_smul,Matrix.trace_add]
  have hb := pauliTraceOrthogonal 4
  unfold PauliTraceOrthogonal at hb
  rw [hb,hb,ite_eq_right h0,ite_eq_right h1,add_zero,smul_zero]

/-- Complete fibres on a commuting affine quartet violate universal UDP. -/
theorem not_udp_of_three_active_complete_quartet {S : Set (PauliLabel 4)} {p q r s : PauliLabel 3}
    (hp : p ∈ threeActiveComplete S) (hq : q ∈ threeActiveComplete S)
    (hr : r ∈ threeActiveComplete S) (hs : s ∈ threeActiveComplete S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hc₁ : commutationPairing p q = 0) (hc₂ : commutationPairing p r = 0) (hc₃ : commutationPairing q r = 0)
    (hsum : pauliLabelAdd (pauliLabelAdd p q) r = s) : ¬ pauliUDP S := by
  classical
  obtain ⟨A,a,b,c,d,hA,htA,hrA,hEq⟩ := three_active_rank_two_from_commuting_quartet
    (threeActiveComplete_mem.mp hp).1 (threeActiveComplete_mem.mp hq).1
    (threeActiveComplete_mem.mp hr).1 (threeActiveComplete_mem.mp hs).1 hpq hpr hqr hc₁ hc₂ hc₃ hsum
  let B (χ : Fin 2) := if χ = 0 then A else 0
  have hB (χ : Fin 2) : (B χ).IsHermitian := by
    by_cases h : χ = 0
    · simpa [B,h] using hA
    · simp [B,h,Matrix.IsHermitian]
  let H := threeActiveLiftZero A
  have hH : H.IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    change (Matrix.blockDiagonal B)ᴴ = Matrix.blockDiagonal B
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun χ => (hB χ).eq)
  have he : H = threeActiveAssembly B := rfl
  have ht : H.trace = 0 := by
    rw [he,threeActiveAssembly_trace,Fin.sum_univ_two]
    norm_num [B,htA]
  have hrank : H.rank = 2 := by
    have h := rank_reindexed_hermitian_blocks threeActiveRegisterIndex B hB hH
    change H.rank = ∑ χ, (B χ).rank at h
    rw [Fin.sum_univ_two] at h
    simpa [B,hrA] using h
  intro hudp
  refine (pauliUDP_iff_no_rank_two S).mp hudp H ⟨hH,ht,?_⟩ hrank
  intro t ht'
  change (pauliObservable t * threeActiveLiftZero A).trace = 0
  rw [hEq]
  simp only [threeActiveLiftZero_add,threeActiveLiftZero_smul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,three_pairing_zero_of_complete hp ht',three_pairing_zero_of_complete hq ht',
    three_pairing_zero_of_complete hr ht',three_pairing_zero_of_complete hs ht',smul_zero,add_zero]

end PauliTomography

#print axioms PauliTomography.not_udp_of_three_active_complete_quartet
