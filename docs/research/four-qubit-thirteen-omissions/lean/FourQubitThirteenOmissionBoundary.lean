import RankSixPhysicalFrequency
import RankSixRetainedCentreExclusion

open Matrix Finset Unitary

namespace PauliTomography

private theorem rankSixActiveEquiv_binary (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (x : SixVector) :
    frozenBinaryEquiv 3 (rankSixActiveEquiv B x) = B.equivFun.symm x :=
  (frozenBinaryEquiv 3).apply_symm_apply _

private theorem rankSixActive_equiv_of_basis (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (i : Fin 6) : B.equivFun.symm (sixUnit i) = B i := by
  apply B.equivFun.injective
  rw [B.equivFun.apply_symm_apply]
  ext j
  simp [sixUnit,Pi.single_apply,eq_comm]

private theorem chart_omitted_basis_and_central {S : Set (PauliLabel 4)}
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (d : Fin 6 → Fin 2)
    (hB : ∀ i, threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (B i)) (d i) ∉ S)
    (hC : threeActiveCentralLabel 0 1 ∉ S) :
    (∀ i, (sixUnit i,rankSixCentralEquiv (d i)) ∈ rankSixChart B S) ∧ ((0,1) : SixFibreLabel) ∈ rankSixChart B S := by
  constructor
  · intro i
    rw [rankSixChart_mem,rankSixChartLabel_spec,rankSixActive_equiv_of_basis]
    change threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (B i))
      (rankSixCentralEquiv.symm (rankSixCentralEquiv (d i))) ∉ S
    rw [Equiv.symm_apply_apply]
    exact hB i
  · rw [rankSixChart_mem,rankSixChartLabel_spec]
    change threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (B.equivFun.symm 0)) (rankSixBit 1) ∉ S
    rw [map_zero]
    exact hC

private theorem rankSixChart_complete_quartet_not_udp (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (S : Set (PauliLabel 4)) (T : Finset SixFibreLabel)
    (hT : ∀ x ∈ T, rankSixChartLabel B x ∉ S)
    (h : RankSixCompleteQuartet (rankSixChartPairing B) T) : ¬ pauliUDP S := by
  obtain ⟨q,hq,h0,hs,hc,hm⟩ := h
  let p (i : Fin 4) := rankSixActiveEquiv B (q i)
  have hp : Function.Injective p := (rankSixActiveEquiv B).injective.comp hq
  have hPn (i : Fin 4) : p i ≠ 0 := by
    intro hz
    have he := congrArg (frozenBinaryEquiv 3) hz
    change frozenBinaryEquiv 3 (rankSixActiveEquiv B (q i)) = 0 at he
    rw [rankSixActiveEquiv_binary] at he
    exact h0 i (B.equivFun.symm.injective (he.trans B.equivFun.symm.map_zero.symm))
  have hmem (i : Fin 4) : p i ∈ threeActiveComplete S := by
    rw [threeActiveComplete_mem]
    refine ⟨hPn i,fun z => ?_⟩
    have h : rankSixChartLabel B (q i,rankSixCentralEquiv z) ∉ S := hT _ (hm i (rankSixCentralEquiv z))
    rw [rankSixChartLabel_spec] at h
    change threeActiveCentralLabel (p i) (rankSixCentralEquiv.symm (rankSixCentralEquiv z)) ∉ S at h
    rwa [Equiv.symm_apply_apply] at h
  have hc' (i j : Fin 4) : commutationPairing (p i) (p j) = 0 := by
    rw [commutationPairing_eq_binary]
    change frozenBinaryPairing (frozenBinaryEquiv 3 (rankSixActiveEquiv B (q i)))
      (frozenBinaryEquiv 3 (rankSixActiveEquiv B (q j))) = 0
    rw [rankSixActiveEquiv_binary,rankSixActiveEquiv_binary]
    exact hc i j
  have hadd : pauliLabelAdd (pauliLabelAdd (p 0) (p 1)) (p 2) = p 3 := by
    apply (frozenBinaryEquiv 3).injective
    rw [frozenBinaryEquiv_add,frozenBinaryEquiv_add]
    dsimp only [p]
    simp only [rankSixActiveEquiv_binary]
    rw [← map_add,← map_add]
    apply congrArg B.equivFun.symm
    have hh : q 0 + q 1 + q 2 + q 3 = 0 := by simpa only [Fin.sum_univ_four,add_assoc] using hs
    funext i
    have hh' := congrFun hh i
    change ((q 0 + q 1 + q 2) i + q 3 i) = 0 at hh'
    exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ hh'
  exact not_udp_of_three_active_complete_quartet (hmem 0) (hmem 1) (hmem 2) (hmem 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 1) (hp h))
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (hp h))
    (fun h => (by decide : (1 : Fin 4) ≠ 2) (hp h)) (hc' 0 1) (hc' 0 2) (hc' 1 2) hadd

private theorem no_four_qubit_separation_with_omitted_centre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 6)
    (hcard : (omittedLabels S).card = 12)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcentre : threeActiveCentralLabel 0 1 ∉ S) : pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,hR⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨B,d,e,hB,he⟩ := exists_active_basis_for_rank_six hrank hform
  obtain ⟨hBase,hC⟩ := chart_omitted_basis_and_central B d hB hcentre
  have hDiag (x : SixVector) : rankSixChartPairing B x x = 0 := frozenBinaryPairing_diag _
  have hPair (i : Fin 3) : rankSixChartPairing B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0 := by
    unfold rankSixChartPairing
    rw [rankSixActive_equiv_of_basis,rankSixActive_equiv_of_basis]
    exact he i
  have hN := rankSixChart_no_four B S (four_qubit_exactly_twelve_has_three_pairs hUDP hbad hcard).2
  let T := rankSixChart B S
  let P := rankSixChartPairing B
  let b₀ (i : Fin 6) := rankSixCentralEquiv (d i)
  have hT : T.card = 12 := (rankSixChart_card B S hform).trans hcard
  have h := rank_six_good_frequency_or_complete_quartet P (rankSixChart B S) hDiag hT hC b₀ hBase e hPair hN
  rcases h with h | h
  · obtain ⟨z,hz⟩ := h
    exact physical_rank_six_good_frequency_excludes_kernel B hH hpos hR hform z hz
  · exact rankSixChart_complete_quartet_not_udp B S T (fun x => (rankSixChart_mem B S x).mp) h hUDP

/-- Any four-qubit frozen Pauli measurement family that distinguishes all
pure states but has an indistinguishable pure and mixed pair omits at
least thirteen labels. -/
theorem four_qubit_udp_not_uda_support_ge_thirteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) : 13 ≤ (omittedLabels S).card := by
  classical
  by_contra! hcard
  have hCard : (omittedLabels S).card = 12 := by
    have h := four_qubit_udp_not_uda_support_ge_twelve hUDP hbad
    omega
  have hr := (four_qubit_exactly_twelve_rank_six_span_seven hUDP hbad hCard).1
  obtain ⟨U,e,s,hs,hu,hform,he,hC⟩ := four_qubit_twelve_separation_omits_centre_in_aligned_chart hUDP hbad hCard
  have hRank := (omitted_rank_image_eq e S he).trans hr
  have hCard' := (omitted_card_image_eq e S).trans hCard
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hu S).mpr hUDP
  have hgood := no_four_qubit_separation_with_omitted_centre hUDP' hRank hCard' hform hC
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hk : InMeasurementKernel (e '' S) K := (inMeasurementKernel_signed_unitary_iff U e s hs hu S H).mpr hH
  have hp := positiveCount_unitary_register U H hH.1 hk.1
  have hn : K ≠ 0 := by
    intro h
    have hz := hk.1.eigenvalues_eq_zero_iff.mpr h
    have hcount : positiveCount hk.1 = 0 := by
      unfold positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hz i.val,Pi.zero_apply,lt_self_iff_false] using i.property : False)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia (e '' S)).mp hgood _ hk hn).1
  omega

end PauliTomography

#print axioms PauliTomography.four_qubit_udp_not_uda_support_ge_thirteen
