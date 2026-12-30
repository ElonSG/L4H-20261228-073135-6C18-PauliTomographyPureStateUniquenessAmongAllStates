import IdlePauliAlignment
import BlockDiagonalInertia

open Matrix Finset Unitary

namespace PauliTomography

private def idleRegisterIndex : QubitIndex 3 × Fin 2 ≃ QubitIndex 4 where
  toFun v := Fin.append v.1 (fun _ : Fin 1 => v.2)
  invFun i := (fun j => i (Fin.castAdd 1 j), i 3)
  left_inv v := by
    apply Prod.ext
    · funext i
      change Fin.append v.1 (fun _ : Fin 1 => v.2) (Fin.castAdd 1 i) = _
      exact Fin.append_left _ _ _
    · change Fin.append v.1 (fun _ : Fin 1 => v.2) (Fin.natAdd 3 0) = _
      exact Fin.append_right _ _ _
  right_inv i := by
    funext j
    refine Fin.addCases (m := 3) (n := 1) ?_ ?_ j
    · intro k
      exact Fin.append_left _ _ _
    · intro k
      change Fin.append (fun j => i (Fin.castAdd 1 j)) (fun _ : Fin 1 => i 3) (Fin.natAdd 3 k) =
        i (Fin.natAdd 3 k)
      rw [Fin.append_right]
      fin_cases k
      rfl

private noncomputable def idleLift (A : RegisterMatrix 3) : RegisterMatrix 4 :=
  (Matrix.blockDiagonal (fun _ : Fin 2 => A)).submatrix idleRegisterIndex.symm idleRegisterIndex.symm

private theorem idleLift_observable (p : PauliLabel 3) :
    pauliObservable (idlePauliLabel p) = idleLift (pauliObservable p) := by
  classical
  ext i j
  obtain ⟨⟨i,b⟩,rfl⟩ := idleRegisterIndex.surjective i
  obtain ⟨⟨j,c⟩,rfl⟩ := idleRegisterIndex.surjective j
  simp only [idleLift, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply']
  change (∏ a : Fin (3+1), singlePauli (idlePauliLabel p a)
    (Fin.append i (fun _ : Fin 1 => b) a) (Fin.append j (fun _ : Fin 1 => c) a)) = _
  rw [Fin.prod_univ_add]
  simp only [idlePauliLabel, Fin.append_left, Fin.append_right, Fin.prod_univ_one, Pi.zero_apply, singlePauli]
  by_cases h : b = c
  · simp only [h, ite_true, mul_one]
    rfl
  · simp only [ite_eq_right h, ite_true, mul_zero]

private theorem kernel_eq_idleLift {S : Set (PauliLabel 4)} {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (hform : ∀ q ∉ S, ∃ p, idlePauliLabel p = q) :
    ∃ A : RegisterMatrix 3, A.IsHermitian ∧ H = idleLift A := by
  classical
  choose p hp using fun q : omittedLabels S => hform q.val (mem_omittedLabels.mp q.property)
  let A : RegisterMatrix 3 := ∑ q : omittedLabels S,
    ((observableCoordinate H q.val).re : ℂ) • pauliObservable (p q)
  have hA : A.IsHermitian := by
    change Aᴴ = A
    unfold A
    simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      fun q => (observable_isHermitian (p q)).eq]
  refine ⟨A,hA,?_⟩
  have hsum := measurementKernel_eq_sum_omitted hH
  rw [← Finset.sum_coe_sort] at hsum
  rw [hsum]
  simp_rw [← hp]
  ext i j
  obtain ⟨⟨i,b⟩,rfl⟩ := idleRegisterIndex.surjective i
  obtain ⟨⟨j,c⟩,rfl⟩ := idleRegisterIndex.surjective j
  simp only [Matrix.sum_apply, Matrix.smul_apply, idleLift_observable, idleLift, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.blockDiagonal_apply', A]
  by_cases h : b = c <;> simp [h,hp]

theorem idle_form_no_one_positive {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1)
    (hform : ∀ q ∉ S, ∃ p, idlePauliLabel p = q) : False := by
  obtain ⟨A,hA,hEq⟩ := kernel_eq_idleLift hH hform
  have hA' : (idleLift A).IsHermitian := hEq ▸ hH.1
  have hcount := positiveCount_reindexed_blockDiagonal idleRegisterIndex (fun _ => A) (fun _ => hA) hA'
  have heq : positiveCount hA' = positiveCount hH.1 := by
    have ht {P Q : RegisterMatrix 4} (heq : P = Q) (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
        positiveCount hP = positiveCount hQ := by subst Q; rfl
    exact ht hEq.symm hA' hH.1
  change positiveCount hA' = ∑ _ : Fin 2, positiveCount hA at hcount
  rw [heq,hpos,Fin.sum_univ_two] at hcount
  omega

/-- In rank six, a six-dimensional binary span leaves one truly idle
qubit, so any kernel matrix has even positive inertia. -/
theorem no_four_qubit_separation_of_rank_six_span_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 6)
    (hSpan : Module.finrank (ZMod 2) (omittedBinarySpan S) = 6) : pauliUDA S := by
  by_contra hbad
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨a,b,hpair,hcomm⟩ := exists_idle_pair_of_rank_six_span_six S hrank hSpan
  obtain ⟨U,e,s,hs,hU,hform⟩ := exists_idle_clifford_alignment a b hpair hcomm
  let C := conjStarAlgAut ℂ (RegisterMatrix 4) U
  have hK : InMeasurementKernel (e '' S) (C H) :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  exact idle_form_no_one_positive hK
    ((positiveCount_unitary_register U H hH.1 hK.1).trans hpos) hform

end PauliTomography

#print axioms PauliTomography.idle_form_no_one_positive
#print axioms PauliTomography.no_four_qubit_separation_of_rank_six_span_six
