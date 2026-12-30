import SingleActiveCoordinates
import SingleActiveRank

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

theorem single_active_trace_pairing_re (p : PauliLabel 1) (A : RegisterMatrix 1) :
    (pauliObservable p * A).trace.re = 2 * singleCoefficient A p := by
  unfold singleCoefficient observableCoordinate
  rw [pow_one, show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  ring

private theorem single_active_trace_pairing_im (p : PauliLabel 1) (A : RegisterMatrix 1)
    (hA : A.IsHermitian) : (pauliObservable p * A).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (pauliObservable p * A).trace = (pauliObservable p * A).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
    (observable_isHermitian p).eq, Matrix.trace_mul_comm]

private theorem identify_central_label (q : PauliLabel 4)
    (h : ¬∃ i : Fin 3, q (Fin.natAdd 1 i) = 1 ∨ q (Fin.natAdd 1 i) = 2) :
    ∃ p z, singleActiveCentralLabel p z = q := by
  let p : PauliLabel 1 := fun i => q (Fin.castAdd 3 i)
  let z : CentralThree := fun i => if q (Fin.natAdd 1 i) = 0 then 0 else 1
  refine ⟨p,z,?_⟩
  funext i
  refine Fin.addCases (m := 1) (n := 3) ?_ ?_ i
  · intro a
    exact Fin.append_left _ _ _
  · intro a
    change Fin.append p (fun i => if z i = 0 then (0 : Fin 4) else 3) (Fin.natAdd 1 a) = _
    rw [Fin.append_right]
    have hlocal : ∀ k : Fin 4, ¬(k = 1 ∨ k = 2) →
        (if (if k = 0 then (0 : ZMod 2) else 1) = 0 then 0 else 3) = k := by decide
    exact hlocal _ (not_exists.mp h a)

theorem singleActive_kernel_of_coefficients {S : Set (PauliLabel 4)}
    (B : CentralThree → RegisterMatrix 1)
    (hB : ∀ χ, (B χ).IsHermitian) (ht : (singleActiveAssemble B).trace = 0)
    (hC : ∀ p z, singleActiveCentralLabel p z ∈ S →
      ∑ χ, binaryWalsh z χ * singleCoefficient (B χ) p = 0) :
    InMeasurementKernel S (singleActiveAssemble B) := by
  classical
  refine ⟨singleActive_assemble_hermitian B hB, ht, ?_⟩
  intro q hq
  by_cases htrans : ∃ i : Fin 3, q (Fin.natAdd 1 i) = 1 ∨ q (Fin.natAdd 1 i) = 2
  · obtain ⟨i,hi⟩ := htrans
    exact singleActive_transverse_pairing B q i hi
  obtain ⟨p,z,rfl⟩ := identify_central_label q htrans
  rw [singleActive_central_pairing]
  have hw := hC p z hq
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re, single_active_trace_pairing_re]
    simp_rw [mul_left_comm (binaryWalsh z _) 2, ← Finset.mul_sum, hw, mul_zero]
  · rw [Complex.im_sum, Complex.zero_im]
    apply Finset.sum_eq_zero
    intro χ _
    simp [Complex.mul_im, single_active_trace_pairing_im p _ (hB χ)]

theorem singleActive_coefficients_of_kernel {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (hform : ∀ q ∉ S, ∃ p z, singleActiveCentralLabel p z = q)
    (p : PauliLabel 1) (z : CentralThree) (hq : singleActiveCentralLabel p z ∈ S) :
    ∑ χ, binaryWalsh z χ * singleCoefficient (singleActiveBlock χ H) p = 0 := by
  classical
  let B (χ : CentralThree) := singleActiveBlock χ H
  have he := singleActive_kernel_eq_assembled hH hform
  have h := hH.2.2 _ hq
  rw [he] at h
  change (pauliObservable (singleActiveCentralLabel p z) * singleActiveAssemble B).trace = 0 at h
  rw [singleActive_central_pairing] at h
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, single_active_trace_pairing_re] at hre
  simp_rw [mul_left_comm (binaryWalsh z _) 2, ← Finset.mul_sum] at hre
  exact (mul_eq_zero.mp hre).resolve_left (by norm_num)

/-- Select a single nonzero active Pauli with no retained central
frequencies and isolate it in one block to contradict UDP. -/
theorem singleActive_no_complete_nonidentity {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (p : PauliLabel 1) (hp : p ≠ 0) :
    ∃ z, singleActiveCentralLabel p z ∈ S := by
  classical
  by_contra! hfull
  let A := pauliObservable p
  let B (χ : CentralThree) := if χ = 0 then A else 0
  have hA : A.IsHermitian := observable_isHermitian p
  have hB (χ : CentralThree) : (B χ).IsHermitian := by
    by_cases hχ : χ = 0
    · simp [B,hχ,hA]
    · simp only [B,ite_eq_right hχ]
      exact (Matrix.PosSemidef.zero : (0 : RegisterMatrix 1).PosSemidef).isHermitian
  have htrA : A.trace = 0 := by
    have h := pauliTraceOrthogonal 1 (0 : PauliLabel 1) p
    rw [show pauliObservable (0 : PauliLabel 1) = 1 from pauliObservable_identity,
      Matrix.one_mul, ite_eq_right (Ne.symm hp)] at h
    exact h
  have ht : (singleActiveAssemble B).trace = 0 := by
    rw [singleActive_trace]
    exact Finset.sum_eq_zero (fun χ _ => by by_cases hχ : χ = 0 <;> simp [B,hχ,htrA])
  have hR : A.rank = 2 := by
    have ht' : A*A = 1 := frozen_observable_square p
    have hu : IsUnit A := ⟨⟨A,A,ht',ht'⟩,rfl⟩
    rw [Matrix.rank_of_isUnit A hu]
    decide
  have hr : (singleActiveAssemble B).rank = 2 := by
    rw [singleActive_embed_rank B hB, centralThree_split]
    simp [B,hR,fun χ : NonzeroThree => χ.property]
  apply (pauliUDP_iff_no_rank_two S).mp hUDP _ (singleActive_kernel_of_coefficients B hB ht ?_) hr
  intro q z hq
  have hn : q ≠ p := by
    intro he
    subst q
    exact hfull z hq
  have ho := pauliTraceOrthogonal 1 q p
  rw [ite_eq_right hn] at ho
  have hzero : singleCoefficient A q = 0 := by
    unfold singleCoefficient observableCoordinate A
    rw [ho,zero_div,Complex.zero_re]
  have hzero₀ : singleCoefficient (0 : RegisterMatrix 1) q = 0 := by
    simp [singleCoefficient,observableCoordinate]
  apply Finset.sum_eq_zero
  intro χ _
  by_cases he : χ = 0 <;> simp [B,he,hzero,hzero₀]

end PauliTomography

#print axioms PauliTomography.singleActive_kernel_of_coefficients
#print axioms PauliTomography.singleActive_coefficients_of_kernel
#print axioms PauliTomography.singleActive_no_complete_nonidentity
