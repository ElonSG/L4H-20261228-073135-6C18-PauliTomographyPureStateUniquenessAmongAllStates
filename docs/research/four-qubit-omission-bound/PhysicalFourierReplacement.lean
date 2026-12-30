import ActiveWalshConjugation
import PhysicalRankTwoBlocks
import FourierRankOneBlock

open Matrix
open scoped ComplexOrder

namespace PauliTomography

abbrev NonzeroCentral := {χ : CentralTwo // χ ≠ 0}

/-- Real trace pairing with an active observable, as a real linear map. -/
noncomputable def activeTracePairing (x : ActiveFour) : RegisterMatrix 2 →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap (α := ℝ) (n := QubitIndex 2) (R := ℂ)).comp
    (LinearMap.mulLeft ℝ (pauliObservable (activePauliLabel x))))

theorem activeTracePairing_apply (x : ActiveFour) (P : RegisterMatrix 2) :
    activeTracePairing x P = (pauliObservable (activePauliLabel x) * P).trace.re := rfl

private theorem trace_pairing_conjugate (U P O : RegisterMatrix 2) (s : ℝ)
    (h : U * O * U = (s : ℂ) • O) :
    (O * (U * P * U)).trace = (s : ℂ) * (O * P).trace := by
  calc
    _ = ((U * O * U) * P).trace := by
      rw [← Matrix.mul_assoc O (U * P) U, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem trace_pairing_real {P O : RegisterMatrix 2}
    (hP : P.IsHermitian) (hO : O.IsHermitian) : (O * P).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (O * P).trace = (O * P).trace
  rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, hO.eq, trace_mul_comm]

private theorem sum_central_with_zero (f : CentralTwo → ℝ) :
    (∑ χ, f χ) = f 0 + ∑ χ : NonzeroCentral, f χ := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : CentralTwo)), add_comm]
  congr 1

/-- A missing physical coefficient remains a signed measurement equation
after conjugating the nonzero central blocks. -/
theorem aligned_walsh_missing
    (z : ActiveFour →ₗ[ZMod 2] CentralTwo)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (P : RegisterMatrix 2) (hzero : physicalBlock 0 (activeCentralExpansion b) = P)
    (U A : NonzeroCentral → RegisterMatrix 2)
    (hblocks : ∀ χ : NonzeroCentral, physicalBlock χ (activeCentralExpansion b) = -(U χ * A χ * U χ))
    (x : ActiveFour) (w : CentralTwo)
    (hUchar : ∀ χ, U χ * pauliObservable (activePauliLabel x) * U χ =
      (centralCharacter (z x) χ : ℂ) • pauliObservable (activePauliLabel x))
    (hmiss : b (activePauliLabel x) w = 0) :
    activeTracePairing x P -
      ∑ χ : NonzeroCentral, centralCharacter (w + z x) χ * activeTracePairing x (A χ) = 0 := by
  let p := activePauliLabel x
  have h := physicalBlock_walsh_missing b p w hmiss
  rw [sum_central_with_zero] at h
  simp only [centralCharacter_zero, one_mul, hzero] at h
  have hletter (χ : NonzeroCentral) :
      centralCharacter w χ *
        (observableCoordinate (physicalBlock χ (activeCentralExpansion b)) p).re =
      -(centralCharacter (w + z x) χ * activeTracePairing x (A χ)) / 4 := by
    rw [hblocks]
    unfold observableCoordinate
    rw [Matrix.mul_neg, Matrix.trace_neg, trace_pairing_conjugate _ _ _
      (centralCharacter (z x) χ) (hUchar χ)]
    have hd : (2 : ℂ) ^ 2 = (↑(4 : ℝ) : ℂ) := by norm_num
    rw [hd]
    simp only [Complex.div_ofReal_re, activeTracePairing_apply,
      centralCharacter_add, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hsumLetter :
      (∑ χ : NonzeroCentral, centralCharacter w χ *
        (observableCoordinate (physicalBlock χ (activeCentralExpansion b)) p).re) =
      ∑ χ : NonzeroCentral, -(centralCharacter (w + z x) χ * activeTracePairing x (A χ)) / 4 :=
    Finset.sum_congr rfl (fun χ _ => hletter χ)
  rw [hsumLetter, ← Finset.sum_div, Finset.sum_neg_distrib] at h
  unfold observableCoordinate at h
  have hd : (2 : ℂ) ^ 2 = (↑(4 : ℝ) : ℂ) := by norm_num
  rw [hd, Complex.div_ofReal_re] at h
  change ((pauliObservable p * P).trace.re / 4 +
    -(∑ χ : NonzeroCentral, centralCharacter (w + z x) χ * activeTracePairing x (A χ)) / 4 = 0) at h
  change (pauliObservable p * P).trace.re - _ = _
  linarith

/-- The rank-one Fourier replacement now uses physical frozen blocks and
physical Pauli measurements. The sole matrix premise beyond positivity and
one positive rank-one block is that the conjugated negative blocks sum to it. -/
theorem exists_physical_rank_two_replacement
    (z : ActiveFour →ₗ[ZMod 2] CentralTwo)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (P : RegisterMatrix 2) (hP : P.PosSemidef) (hrP : P.rank = 1)
    (hzero : physicalBlock 0 (activeCentralExpansion b) = P)
    (U : NonzeroCentral → RegisterMatrix 2)
    (hU : ∀ χ, (U χ).IsHermitian ∧ U χ * U χ = 1)
    (hUchar : ∀ χ x, U χ * pauliObservable (activePauliLabel x) * U χ =
      (centralCharacter (z x) χ : ℂ) • pauliObservable (activePauliLabel x))
    (A : NonzeroCentral → RegisterMatrix 2) (hA : ∀ χ, (A χ).PosSemidef)
    (hblocks : ∀ χ : NonzeroCentral, physicalBlock χ (activeCentralExpansion b) = -(U χ * A χ * U χ))
    (hsum : ∑ χ, A χ = P)
    (S : Set (PauliLabel 4))
    (hmiss : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S →
      b (activePauliLabel x) w = 0) :
    ∃ H : RegisterMatrix 4, H.IsHermitian ∧ H.trace = 0 ∧ H.rank = 2 ∧
      ∀ q ∈ S, (pauliObservable q * H).trace = 0 := by
  classical
  let M := {c : ActiveFour × CentralTwo // activeCentralLabel (activePauliLabel c.1) c.2 ∈ S}
  let L (c : M) := activeTracePairing c.val.1
  let sign (χ : NonzeroCentral) (c : M) := centralCharacter (c.val.2 + z c.val.1) χ
  have hv (c : M) : L c P - ∑ χ, sign χ c * L c (A χ) = 0 :=
    aligned_walsh_missing z b P hzero U A hblocks c.val.1 c.val.2
      (fun χ => hUchar χ c.val.1) (hmiss c.val.1 c.val.2 c.property)
  obtain ⟨χ,_,_,_,hpoint⟩ :=
    exists_rank_one_block_preserving_coefficients A hA hP hrP hsum L sign
      (fun χ c => centralCharacter_le_one _ _) hv
  let Q := U χ * P * U χ
  have hQ : Q.PosSemidef := by
    simpa only [(hU χ).1.eq] using hP.mul_mul_conjTranspose_same (U χ)
  have hrQ : Q.rank = 1 := by
    have hu : IsUnit (U χ) := ⟨⟨U χ, U χ, (hU χ).2, (hU χ).2⟩, rfl⟩
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
    unfold Q
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hd,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hd, hrP]
  have htrace : Q.trace = P.trace := by
    unfold Q
    rw [Matrix.trace_mul_cycle, (hU χ).2, Matrix.one_mul]
  let H := twoPhysicalBlocks χ P Q
  have hH := twoPhysicalBlocks_rank_two χ χ.property P Q hP hQ hrP hrQ htrace.symm
  refine ⟨H, hH.1, hH.2.1, hH.2.2, ?_⟩
  intro q hq
  by_cases htrans : ∃ a : Fin 2, q (Fin.natAdd 2 a) = 1 ∨ q (Fin.natAdd 2 a) = 2
  · obtain ⟨a,ha⟩ := htrans
    exact blockDiagonal_transverse_pairing_eq_zero _ q a ha
  have hcentral (a : Fin 2) : q (Fin.natAdd 2 a) = 0 ∨ q (Fin.natAdd 2 a) = 3 := by
    have hna := not_exists.mp htrans a
    generalize q (Fin.natAdd 2 a) = k at *
    fin_cases k <;> simp_all
  let p : PauliLabel 2 := fun a => q (Fin.castAdd 2 a)
  obtain ⟨x,hx⟩ := activePauliLabel_bijective.2 p
  let w : CentralTwo := fun a => if q (Fin.natAdd 2 a) = 0 then 0 else 1
  have hqeq : activeCentralLabel (activePauliLabel x) w = q := by
    rw [hx]
    funext a
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ a
    · intro a
      exact Fin.append_left _ _ _
    · intro a
      change Fin.append p (fun a => if w a = 0 then (0 : Fin 4) else 3) (Fin.natAdd 2 a) = _
      rw [Fin.append_right]
      change (if (if q (Fin.natAdd 2 a) = 0 then (0 : ZMod 2) else 1) = 0 then 0 else 3) =
        q (Fin.natAdd 2 a)
      rcases hcentral a with ha | ha <;>
        rw [ha] <;> decide
  let c : M := ⟨(x,w), hqeq.symm ▸ hq⟩
  have hc := hpoint c
  rw [← hqeq]
  change (pauliObservable (activeCentralLabel (activePauliLabel x) w) *
      twoPhysicalBlocks χ P Q).trace = 0
  unfold twoPhysicalBlocks
  rw [blockDiagonal_observable_pairing]
  have hterms (ψ : CentralTwo) :
      (centralCharacter w ψ : ℂ) *
        (pauliObservable (activePauliLabel x) *
          (if ψ = 0 then P else if ψ = χ.val then -Q else 0)).trace =
      (if ψ = 0 then (pauliObservable (activePauliLabel x) * P).trace else
        if ψ = χ.val then -(centralCharacter w χ : ℂ) *
          (pauliObservable (activePauliLabel x) * Q).trace else 0) := by
    by_cases hp : ψ = 0
    · subst ψ
      simp [centralCharacter_zero]
    · by_cases ht : ψ = χ.val
      · subst ψ
        simp [χ.property, Matrix.trace_neg, mul_neg]
      · simp [hp, ht]
  simp_rw [hterms]
  have hsum' : (∑ ψ : CentralTwo,
      if ψ = 0 then (pauliObservable (activePauliLabel x) * P).trace else
        if ψ = χ.val then -(centralCharacter w χ : ℂ) *
          (pauliObservable (activePauliLabel x) * Q).trace else 0) =
      (pauliObservable (activePauliLabel x) * P).trace -
        (centralCharacter w χ : ℂ) * (pauliObservable (activePauliLabel x) * Q).trace := by
    rw [show (fun ψ : CentralTwo => if ψ = 0 then (pauliObservable (activePauliLabel x) * P).trace else
        if ψ = χ.val then -(centralCharacter w χ : ℂ) *
          (pauliObservable (activePauliLabel x) * Q).trace else 0) =
        (fun ψ => (if ψ = 0 then (pauliObservable (activePauliLabel x) * P).trace else 0) +
          (if ψ = χ.val then -(centralCharacter w χ : ℂ) *
            (pauliObservable (activePauliLabel x) * Q).trace else 0)) by
      funext ψ
      by_cases hp : ψ = 0
      · subst ψ
        simp [Ne.symm χ.property]
      · simp [hp]]
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [hsum']
  unfold Q
  rw [trace_pairing_conjugate _ _ _ (centralCharacter (z x) χ) (hUchar χ x)]
  have him := trace_pairing_real hP.isHermitian (observable_isHermitian (activePauliLabel x))
  apply Complex.ext
  · change L c P - sign χ c * L c P = 0 at hc
    simp [Complex.mul_re, sign, L, c, activeTracePairing_apply, centralCharacter_add] at hc ⊢
    simpa only [mul_assoc] using hc
  · simp [Complex.mul_im, him]

end PauliTomography

#print axioms PauliTomography.exists_physical_rank_two_replacement
