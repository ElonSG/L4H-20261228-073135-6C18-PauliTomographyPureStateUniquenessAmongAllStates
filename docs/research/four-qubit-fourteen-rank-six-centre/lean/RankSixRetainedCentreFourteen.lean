import FourteenFrozenBoundary
import RetainedCentreThirteen

open Matrix Finset Unitary

namespace PauliTomography

private theorem three_active_expansion_eq_assembly (b : PauliLabel 3 → Fin 2 → ℝ) :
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

private theorem coefficients_eq_assembly_exact {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q) :
    let b := fun (p : PauliLabel 3) (z : Fin 2) =>
      (observableCoordinate H (threeActiveCentralLabel p z)).re
    H = threeActiveAssembly (threeActiveBlock b) := by
  classical
  let f (c : PauliLabel 3 × Fin 2) := threeActiveCentralLabel c.1 c.2
  let b (p : PauliLabel 3) (z : Fin 2) := (observableCoordinate H (threeActiveCentralLabel p z)).re
  have hb (p : PauliLabel 3) (z : Fin 2) (hq : f (p,z) ∈ S) : b p z = 0 := by
    unfold b observableCoordinate
    rw [hH.2.2 _ hq,zero_div,Complex.zero_re]
  change H = threeActiveAssembly (threeActiveBlock b)
  rw [measurementKernel_eq_sum_omitted hH,← three_active_expansion_eq_assembly]
  let W : Finset (PauliLabel 3 × Fin 2) := univ.filter (fun c => f c ∉ S)
  have himage : W.image f = omittedLabels S := by
    ext q
    simp only [W,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,mem_omittedLabels]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact hc
    · intro hq
      obtain ⟨p,z,rfl⟩ := hform q hq
      exact ⟨(p,z),hq,rfl⟩
  rw [← himage,Finset.sum_image (fun _ _ _ _ h => threeActiveCentralLabel_injective h)]
  let g (c : PauliLabel 3 × Fin 2) := (b c.1 c.2 : ℂ) • pauliObservable (f c)
  change (∑ c ∈ W, g c) = _
  rw [show W = univ.filter (fun c => f c ∉ S) from rfl,Finset.sum_filter]
  have hg : (∑ c : PauliLabel 3 × Fin 2, if f c ∉ S then g c else 0) = ∑ c, g c := by
    apply Finset.sum_congr rfl
    rintro ⟨p,z⟩ _
    by_cases h : f (p,z) ∈ S
    · simp [g,h,hb p z h]
    · simp [h]
  rw [hg,Fintype.sum_prod_type]

private theorem complete_direction_label_budget_fourteen {S : Set (PauliLabel 4)}
    (hcard : (omittedLabels S).card = 14) : (threeActiveComplete S).card ≤ 7 := by
  classical
  let C := threeActiveComplete S
  let f (x : C × Fin 2) : omittedLabels S :=
    ⟨threeActiveCentralLabel x.1.val x.2, mem_omittedLabels.mpr
      ((threeActiveComplete_mem.mp x.1.property).2 x.2)⟩
  have hf : Function.Injective f := by
    intro x y he
    have h := threeActiveCentralLabel_injective (a₁ := (x.1.val,x.2)) (a₂ := (y.1.val,y.2))
      (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun w : PauliLabel 3 × Fin 2 => w.2) h)
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcard] at hle
  change C.card ≤ 7
  omega

/-- At fourteen omissions, the aligned rank-six case cannot retain the
central Z measurement. The witness uses complete active fibres, and the
rank-six basis supplies three pairs among them. -/
theorem no_four_qubit_rank_six_separation_retained_centre_fourteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hRank : (omittedCommutationMatrix S).rank = 6)
    (hCard : (omittedLabels S).card = 14)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcentre : threeActiveCentralLabel 0 1 ∈ S) : pauliUDA S := by
  classical
  by_contra hbad
  have hIdentity := identity_retained_at_fourteen hUDP hbad hCard
  obtain ⟨H, hH, hpos, hRankH⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let b (p : PauliLabel 3) (z : Fin 2) := (observableCoordinate H (threeActiveCentralLabel p z)).re
  let B := threeActiveBlock b
  let hB := threeActiveBlock_hermitian b
  have hEq : H = threeActiveAssembly B := coefficients_eq_assembly_exact hH hform
  have hb (p : PauliLabel 3) (z : Fin 2) (hm : threeActiveCentralLabel p z ∈ S) : b p z = 0 := by
    unfold b observableCoordinate
    rw [hH.2.2 _ hm, zero_div, Complex.zero_re]
  have hLabel : threeActiveCentralLabel 0 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  have h0 : b 0 0 = 0 := hb 0 0 (hLabel.symm ▸ hIdentity)
  have h1 : b 0 1 = 0 := hb 0 1 hcentre
  have htrace (χ : Fin 2) : (B χ).trace = 0 := by
    change (threeActiveBlock b χ).trace = 0
    rw [threeActiveBlock_trace]
    simp [threeActiveCoefficient, h0, h1]
  have hh : (threeActiveAssembly B).IsHermitian := hEq ▸ hH.1
  have hTransfer {M N : RegisterMatrix 4} (he : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
      positiveCount hM = positiveCount hN := by subst N; rfl
  have hpos' : positiveCount hh = 1 := (hTransfer hEq hH.1 hh).symm.trans hpos
  have hs := positiveCount_reindexed_blockDiagonal threeActiveRegisterIndex B hB hh
  change positiveCount hh = ∑ χ, positiveCount (hB χ) at hs
  rw [hpos', Fin.sum_univ_two] at hs
  have hzBlock : ∃ χ, B χ = 0 := by
    have hOne : positiveCount (hB 0) = 0 ∨ positiveCount (hB 1) = 0 := by omega
    rcases hOne with h | h
    · refine ⟨0, ?_⟩
      by_contra hn
      have hp := (positive_negative_counts_pos (hB 0) (htrace 0) hn).1
      omega
    · refine ⟨1, ?_⟩
      by_contra hn
      have hp := (positive_negative_counts_pos (hB 1) (htrace 1) hn).1
      omega
  obtain ⟨χ, hχ⟩ := hzBlock
  have hEach (p : PauliLabel 3) (z : Fin 2) (hp : threeActiveCentralLabel p z ∉ S) :
      p ∈ threeActiveComplete S := by
    have hz₀ : b p z ≠ 0 := by
      intro h
      have hNZ := all_fourteen_kernel_coordinates_nonzero hUDP hCard hH hpos _
        (mem_omittedLabels.mpr hp)
      have h' : (observableCoordinate H (threeActiveCentralLabel p z)).re = 0 := h
      exact hNZ ((observableCoordinate_ofReal hH.1 _).symm.trans (by rw [h', Complex.ofReal_zero]))
    have hp0 : p ≠ 0 := by
      intro he
      subst p
      fin_cases z
      · exact hz₀ h0
      · exact hz₀ h1
    apply threeActiveComplete_mem.mpr
    refine ⟨hp0, fun y hy => ?_⟩
    have hχ' : threeActiveCoefficient b χ p = 0 := by
      have h := threeActiveBlock_coefficient b χ p
      change (observableCoordinate (B χ) p).re = _ at h
      rw [hχ] at h
      simpa [observableCoordinate] using h.symm
    have hy' := hb p y hy
    apply hz₀
    fin_cases χ <;> fin_cases z <;> fin_cases y <;>
      norm_num [threeActiveCoefficient, threeCentralSign] at hχ' hy' ⊢ <;> linarith
  obtain ⟨U,hU,htraceU,hposU,hRankU,c,hc⟩ :=
    three_active_retained_centre_one_block hH hpos hform hcentre
  let C := threeActiveComplete S
  obtain ⟨Q,d,e,hQ,hPair⟩ := exists_active_basis_for_rank_six hRank hform
  let f : Fin 3 × Bool ↪ PauliLabel 3 :=
    ⟨fun x => (frozenBinaryEquiv 3).symm (Q (e x)),
      (frozenBinaryEquiv 3).symm.injective.comp (Q.injective.comp e.injective)⟩
  have hf (x : Fin 3 × Bool) : f x ∈ C := hEach _ (d (e x)) (hQ (e x))
  have hPairs (i : Fin 3) : commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
    rw [commutationPairing_eq_binary]
    change frozenBinaryPairing ((frozenBinaryEquiv 3) ((frozenBinaryEquiv 3).symm (Q (e (i,false)))))
      ((frozenBinaryEquiv 3) ((frozenBinaryEquiv 3).symm (Q (e (i,true))))) ≠ 0
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hPair i
  have hMatch := matched_support_gt_half_dimension C c hU hc htraceU hposU
    (hRankU.symm ▸ hRankH) 3 f hf
    (fun i => observables_anticommute_of_nonzero_pairing _ _ (hPairs i))
  have hBudget : (C.card : ℝ) ≤ 7 := by exact_mod_cast complete_direction_label_budget_fourteen hCard
  norm_num at hMatch
  linarith

end PauliTomography

#print axioms PauliTomography.no_four_qubit_rank_six_separation_retained_centre_fourteen
