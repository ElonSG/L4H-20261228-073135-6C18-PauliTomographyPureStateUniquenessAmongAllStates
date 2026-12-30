import FourQubitThirteenOmissionBoundary

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem centralCharacter_ne_zero (z χ : CentralTwo) : centralCharacter z χ ≠ 0 := by
  unfold centralCharacter
  split <;> norm_num

private theorem centralCharacter_swap (z w : CentralTwo) : centralCharacter z w = centralCharacter w z := by
  simp only [centralCharacter,mul_comm (z 0) (w 0),mul_comm (z 1) (w 1)]

private theorem centralCharacter_add_right (z x y : CentralTwo) :
    centralCharacter z (x+y) = centralCharacter z x * centralCharacter z y := by
  rw [centralCharacter_swap z _,centralCharacter_add,centralCharacter_swap x z,centralCharacter_swap y z]

private theorem at_most_one_positive_block (b : PauliLabel 2 → CentralTwo → ℝ)
    (hpos : positiveCount (expansion_hermitian b) = 1) (a c : CentralTwo) (hneq : a ≠ c) :
    positiveCount (block_hermitian b a) = 0 ∨ positiveCount (block_hermitian b c) = 0 := by
  classical
  let B (χ : CentralTwo) := physicalBlock χ (activeCentralExpansion b)
  let p (χ : CentralTwo) := positiveCount (block_hermitian b χ)
  have he := activeCentralExpansion_eq_blockDiagonal b
  have hBD : ((Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).IsHermitian :=
    he ▸ expansion_hermitian b
  have h := positiveCount_physical_block_diagonal B (block_hermitian b) hBD
  have hcount {X Y : RegisterMatrix 4} (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
      positiveCount hX = positiveCount hY := by subst Y; rfl
  have hn : ∑ χ, p χ = 1 := h.symm.trans ((hcount he _ _).symm.trans hpos)
  have hle : p a + p c ≤ 1 := by
    rw [← hn]
    calc
      _ = ∑ w ∈ ({a,c} : Finset CentralTwo), p w := by simp [hneq]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  change p a = 0 ∨ p c = 0
  omega

private theorem block_trace_eq_coeff (b : PauliLabel 2 → CentralTwo → ℝ) (χ : CentralTwo) :
    (physicalBlock χ (activeCentralExpansion b)).trace.re = 4 * ∑ z, b (activePauliLabel 0) z * centralCharacter z χ := by
  have h := physicalBlock_coordinate b (activePauliLabel 0) χ
  rw [identity_coordinate] at h
  linarith

private theorem expansion_trace_coefficient_zero (b : PauliLabel 2 → CentralTwo → ℝ)
    (htr : (activeCentralExpansion b).trace = 0) : b (activePauliLabel 0) 0 = 0 := by
  have h := physicalBlock_walsh_recover b (activePauliLabel 0) 0
  have h1 (χ : CentralTwo) : centralCharacter 0 χ = 1 := by simp [centralCharacter]
  simp_rw [h1,one_mul,identity_coordinate,← Finset.sum_div] at h
  have hsplit : (activeCentralExpansion b).trace = ∑ χ, (physicalBlock χ (activeCentralExpansion b)).trace := by
    unfold Matrix.trace
    rw [← Equiv.sum_comp blockIndexEquiv,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  rw [← Complex.re_sum,← hsplit,htr,Complex.zero_re,zero_div] at h
  linarith

private theorem exists_zero_block_with_central_character
    (b : PauliLabel 2 → CentralTwo → ℝ) (τ : CentralTwo)
    (hb : ∀ w, centralCharacter w τ ≠ -1 → b (activePauliLabel 0) w = 0)
    (hpos : positiveCount (expansion_hermitian b) = 1) :
    ∃ χ : CentralTwo, physicalBlock χ (activeCentralExpansion b) = 0 := by
  classical
  let A (χ : CentralTwo) := physicalBlock χ (activeCentralExpansion b)
  have hopp (χ : CentralTwo) : (A (χ+τ)).trace.re = -(A χ).trace.re := by
    have he (w : CentralTwo) : b (activePauliLabel 0) w * centralCharacter w (χ+τ) =
        -(b (activePauliLabel 0) w * centralCharacter w χ) := by
      rw [centralCharacter_add_right]
      by_cases hw : centralCharacter w τ = -1
      · rw [hw]; ring
      · rw [hb w hw,zero_mul,zero_mul,neg_zero]
    change (physicalBlock (χ+τ) (activeCentralExpansion b)).trace.re =
      -(physicalBlock χ (activeCentralExpansion b)).trace.re
    rw [block_trace_eq_coeff,block_trace_eq_coeff]
    simp_rw [he,Finset.sum_neg_distrib,mul_neg]
  obtain ⟨κ,hκ,hκτ⟩ : ∃ κ : CentralTwo, κ ≠ 0 ∧ κ ≠ τ := by
    have h : ∀ t : CentralTwo, ∃ d : CentralTwo, d ≠ 0 ∧ d ≠ t := by decide
    exact h τ
  have hchoose (χ : CentralTwo) : ∃ t : CentralTwo, (t = χ ∨ t = χ+τ) ∧ 0 ≤ (A t).trace.re := by
    by_cases hn : 0 ≤ (A χ).trace.re
    · exact ⟨χ,Or.inl rfl,hn⟩
    · exact ⟨χ+τ,Or.inr rfl,by rw [hopp]; linarith⟩
  obtain ⟨a,ha,hA⟩ := hchoose 0
  obtain ⟨c,hc,hC⟩ := hchoose κ
  have hne : a ≠ c := by
    intro h
    subst c
    rcases ha with rfl | ha
    · rcases hc with he | he
      · exact hκ he.symm
      · have h0 : κ+τ = 0 := he.symm
        have heq : κ = τ := by
          funext i
          exact (show ∀ x y : ZMod 2, x+y=0 → x=y by decide) _ _ (congrFun h0 i)
        exact hκτ heq
    · rw [zero_add] at ha
      subst a
      rcases hc with he | he
      · exact hκτ he.symm
      · have hκ0 : κ = 0 := by
          apply add_right_cancel (b := τ)
          rwa [zero_add,eq_comm]
        exact hκ hκ0
  have hex (χ : CentralTwo) (hχ : 0 ≤ (A χ).trace.re)
      (hp : positiveCount (block_hermitian b χ) = 0) : A χ = 0 := by
    have hPSD : (-A χ).PosSemidef := neg_psd_of_positiveCount_zero (block_hermitian b χ) hp
    have hs : 0 ≤ (-A χ).trace.re := (Complex.le_def.mp hPSD.trace_nonneg).1
    rw [Matrix.trace_neg,Complex.neg_re] at hs
    have htr : (A χ).trace = 0 := by
      apply Complex.ext
      · simpa using le_antisymm (neg_nonneg.mp hs) hχ
      · have hh := Matrix.IsHermitian.trace_eq_sum_eigenvalues (block_hermitian b χ)
        change (A χ).trace = _ at hh
        rw [hh]
        simp
    by_contra hn
    have hp' := (positive_negative_counts_pos (block_hermitian b χ) htr hn).1
    omega
  rcases at_most_one_positive_block b hpos a c hne with h | h
  · exact ⟨a,hex a hA h⟩
  · exact ⟨c,hex c hC h⟩

/-- A unique nonzero block-to-block Pauli coefficient cannot coexist
with one positive eigenvalue and at most two nonidentity central frequencies. -/
theorem singleton_fibre_coefficient_zero_with_two_central_frequencies
    (b : PauliLabel 2 → CentralTwo → ℝ) (z z' : CentralTwo)
    (hcentre : ∀ w ≠ 0, w ≠ z → w ≠ z' → b (activePauliLabel 0) w = 0)
    (htr : (activeCentralExpansion b).trace = 0) (hpos : positiveCount (expansion_hermitian b) = 1)
    (p : PauliLabel 2) (w : CentralTwo) (huniq : ∀ w' ≠ w, b p w' = 0) : b p w = 0 := by
  classical
  have hτ : ∃ τ : CentralTwo, (z ≠ 0 → centralCharacter z τ = -1) ∧
      (z' ≠ 0 → centralCharacter z' τ = -1) := by
    have h : ∀ x y : CentralTwo, ∃ τ : CentralTwo,
      (x ≠ 0 → x 0 * τ 0 + x 1 * τ 1 = 1) ∧ (y ≠ 0 → y 0 * τ 0 + y 1 * τ 1 = 1) := by decide
    obtain ⟨τ,hx,hy⟩ := h z z'
    refine ⟨τ,fun hz => ?_,fun hz => ?_⟩
    · rw [centralCharacter,hx hz]
      exact ite_eq_right (by decide)
    · rw [centralCharacter,hy hz]
      exact ite_eq_right (by decide)
  obtain ⟨τ,hx,hy⟩ := hτ
  have hb (w : CentralTwo) (hn : centralCharacter w τ ≠ -1) : b (activePauliLabel 0) w = 0 := by
    by_cases hw : w = 0
    · rw [hw]
      exact expansion_trace_coefficient_zero b htr
    · exact hcentre w hw (fun h => hn (h.symm ▸ hx (h ▸ hw))) (fun h => hn (h.symm ▸ hy (h ▸ hw)))
  obtain ⟨χ,hχ⟩ := exists_zero_block_with_central_character b τ hb hpos
  have h := physicalBlock_coordinate b p χ
  rw [hχ,Finset.sum_eq_single w] at h
  · have he : b p w * centralCharacter w χ = 0 := by simpa [observableCoordinate] using h.symm
    exact (mul_eq_zero.mp he).resolve_right (centralCharacter_ne_zero _ _)
  · intro x _ hx
    rw [huniq x hx,zero_mul]
  · simp

private theorem pauli_observable_pairing_expansion (b : PauliLabel 2 → CentralTwo → ℝ)
    (p : PauliLabel 2) (w : CentralTwo) :
    (pauliObservable (activeCentralLabel p w) * activeCentralExpansion b).trace = (b p w : ℂ) * 16 := by
  classical
  let f (q : PauliLabel 2 × CentralTwo) := activeCentralLabel q.1 q.2
  have hinj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    let e : ActiveFour ≃ PauliLabel 2 := Equiv.ofBijective activePauliLabel activePauliLabel_bijective
    have he : physicalFibreLabel (e.symm x,u) = physicalFibreLabel (e.symm y,v) := by
      unfold physicalFibreLabel
      change activeCentralLabel (e (e.symm x)) u = activeCentralLabel (e (e.symm y)) v
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h
    have h := physicalFibreLabel_injective he
    have h' := congrArg (fun x : FibreLabel => x.2) h
    exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) h'
  have h := pauliTraceOrthogonal 4
  unfold PauliTraceOrthogonal at h
  have hs : activeCentralExpansion b = ∑ x : PauliLabel 2 × CentralTwo,
        (b x.1 x.2 : ℂ) • pauliObservable (f x) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hs]
  change (pauliObservable (f (p,w)) * (∑ x : PauliLabel 2 × CentralTwo,
    (b x.1 x.2 : ℂ) • pauliObservable (f x))).trace = _
  simp only [Finset.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,h]
  rw [Finset.sum_eq_single (p,w)]
  · norm_num
  · intro x _ hx
    rw [ite_eq_right (fun he => hx (hinj he).symm),mul_zero]
  · simp

/-- With at most two omitted nonidentity central frequencies, a singleton active
fibre cannot belong to a thirteen-omission UDP/UDA separation. -/
theorem pauliUDA_of_thirteen_with_two_central_frequencies_and_singleton
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (z z' : CentralTwo) (hcentre : ∀ w ≠ 0, w ≠ z → w ≠ z' → activeCentralLabel (activePauliLabel 0) w ∈ S)
    (p : PauliLabel 2) (w : CentralTwo) (hmiss : activeCentralLabel p w ∉ S)
    (hsingle : ∀ v ≠ w, activeCentralLabel p v ∈ S) : pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,hR⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨b,he,hb⟩ := exists_normal_form_expansion hH hform
  have ht : (activeCentralExpansion b).trace = 0 := by rw [← he]; exact hH.2.1
  have hp : positiveCount (expansion_hermitian b) = 1 := by cases he; exact hpos
  have hX : ∀ p w, activeCentralLabel p w ∈ S → b p w = 0 := by
    intro q v h
    obtain ⟨x,rfl⟩ := activePauliLabel_bijective.2 q
    exact hb x v (fun hC => hC h)
  have hz := singleton_fibre_coefficient_zero_with_two_central_frequencies b z z'
    (fun v hv hn hn' => hX _ _ (hcentre v hv hn hn')) ht hp p w (fun v hv => hX _ _ (hsingle v hv))
  let q := activeCentralLabel p w
  have hq : (pauliObservable q * H).trace = 0 := by
    rw [he]
    change (pauliObservable (activeCentralLabel p w) * activeCentralExpansion b).trace = 0
    rw [pauli_observable_pairing_expansion,hz,Complex.ofReal_zero,zero_mul]
  let S' := insert q S
  have hUDP' : pauliUDP S' := by
    intro ρ σ hρ hσ hdata
    exact hUDP ρ σ hρ hσ (fun p hp => hdata p (Set.mem_insert_of_mem q hp))
  have hH' : InMeasurementKernel S' H := by
    refine ⟨hH.1,hH.2.1,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hq
    · exact hH.2.2 x hx
  have hn : H ≠ 0 := by
    intro he
    rw [he,Matrix.rank_zero] at hR
    omega
  have hbad' : ¬ pauliUDA S' := by
    intro hu
    have hI := ((pauliUDA_iff_inertia S').mp hu H hH' hn).1
    have hpos' : positiveCount hH'.1 = 1 := hpos
    omega
  have he' : omittedLabels S' = (omittedLabels S).erase q := by
    ext x
    simp only [mem_omittedLabels,Finset.mem_erase,Set.mem_insert_iff,not_or,S']
  have hl := four_qubit_udp_not_uda_support_ge_thirteen hUDP' hbad'
  rw [he',Finset.card_erase_of_mem (mem_omittedLabels.mpr hmiss),hcard] at hl
  omega

end PauliTomography

#print axioms PauliTomography.singleton_fibre_coefficient_zero_with_two_central_frequencies
#print axioms PauliTomography.pauliUDA_of_thirteen_with_two_central_frequencies_and_singleton
