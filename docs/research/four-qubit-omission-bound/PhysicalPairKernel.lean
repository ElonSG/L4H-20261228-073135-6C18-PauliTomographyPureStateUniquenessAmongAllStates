import TracelessPauliCoordinates

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem coefficient_of_real_trace (P : RegisterMatrix 2) (x : ActiveFour) :
    activeCoefficient P x = (pauliObservable (activePauliLabel x) * P).trace.re / 4 := by
  unfold activeCoefficient observableCoordinate
  rw [show (2 : ℂ) ^ 2 = (↑(4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]

/-- Rank-one physical blocks with matching Fourier constraints yield a
rank-two kernel witness for the entire frozen measurement set. -/
theorem twoPhysicalBlocks_mem_kernel
    {S : Set (PauliLabel 4)} (χ : NonzeroCentral)
    (P Q : RegisterMatrix 2) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (ht : P.trace = Q.trace) (hrP : P.rank = 1) (hrQ : Q.rank = 1)
    (hcoord : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S →
      activeCoefficient P x - centralCharacter w χ * activeCoefficient Q x = 0) :
    InMeasurementKernel S (twoPhysicalBlocks χ P Q) ∧ (twoPhysicalBlocks χ P Q).rank = 2 := by
  classical
  have hH := twoPhysicalBlocks_rank_two χ χ.property P Q hP hQ hrP hrQ ht
  refine ⟨⟨hH.1,hH.2.1,?_⟩,hH.2.2⟩
  intro q hq
  by_cases hx : ∃ a : Fin 2, q (Fin.natAdd 2 a) = 1 ∨ q (Fin.natAdd 2 a) = 2
  · obtain ⟨a,ha⟩ := hx
    exact blockDiagonal_transverse_pairing_eq_zero _ q a ha
  have hlocal : ∀ k : Fin 4, ¬(k = 1 ∨ k = 2) → k = 0 ∨ k = 3 := by decide
  let p : PauliLabel 2 := fun a => q (Fin.castAdd 2 a)
  obtain ⟨x,he⟩ := activePauliLabel_bijective.2 p
  let w : CentralTwo := fun a => if q (Fin.natAdd 2 a) = 0 then 0 else 1
  have hqeq : activeCentralLabel (activePauliLabel x) w = q := by
    rw [he]
    funext a
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ a
    · intro a
      exact Fin.append_left _ _ _
    · intro a
      change Fin.append p (fun a => if w a = 0 then (0 : Fin 4) else 3) (Fin.natAdd 2 a) = _
      rw [Fin.append_right]
      change (if (if q (Fin.natAdd 2 a) = 0 then (0 : ZMod 2) else 1) = 0 then 0 else 3) =
        q (Fin.natAdd 2 a)
      rcases hlocal _ (not_exists.mp hx a) with ha | ha <;> rw [ha] <;> decide
  have hm := hcoord x w (hqeq.symm ▸ hq)
  rw [← hqeq]
  unfold twoPhysicalBlocks
  rw [blockDiagonal_observable_pairing, central_sum_split]
  simp only [centralCharacter_zero, Complex.ofReal_one, one_mul, ite_true]
  let O := pauliObservable (activePauliLabel x)
  have hrest :
      (∑ ψ : NonzeroCentral, (centralCharacter w ψ : ℂ) *
        (O * (if ψ.val = 0 then P else if ψ.val = χ.val then -Q else 0)).trace) =
        -(centralCharacter w χ : ℂ) * (O * Q).trace := by
    rw [Finset.sum_eq_single χ]
    · simp [χ.property, Matrix.trace_neg, mul_neg]
    · intro ψ _ hψ
      have hn : ψ.val ≠ χ.val := fun h => hψ (Subtype.ext h)
      simp [ψ.property, hn]
    · simp
  rw [hrest]
  have hreal (A : RegisterMatrix 2) (hA : A.IsHermitian) : (O * A).trace.im = 0 := by
    have hO : O.IsHermitian := observable_isHermitian _
    apply Complex.conj_eq_iff_im.mp
    change star (O * A).trace = (O * A).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hO.eq, hA.eq, Matrix.trace_mul_comm]
  change (O * P).trace + -(centralCharacter w χ : ℂ) * (O * Q).trace = 0
  rw [coefficient_of_real_trace, coefficient_of_real_trace] at hm
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.zero_re]
    change (O * P).trace.re / 4 - centralCharacter w χ * ((O * Q).trace.re / 4) = 0 at hm
    linarith
  · simp [Complex.mul_im, hreal P hP.isHermitian, hreal Q hQ.isHermitian]

end PauliTomography

#print axioms PauliTomography.twoPhysicalBlocks_mem_kernel
