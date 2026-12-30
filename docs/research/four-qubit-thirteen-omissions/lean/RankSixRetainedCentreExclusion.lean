import RankSixCompleteFibreLimit
import OmittedRankTransport
import TwelveOmissionSpanBoundary

open Matrix Finset Unitary

namespace PauliTomography

/-- The rank-six physical chart at twelve omissions cannot separate UDP
from UDA if the central Z is retained. -/
theorem no_four_qubit_separation_with_retained_centre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 6)
    (hcard : (omittedLabels S).card = 12)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcentre : threeActiveCentralLabel 0 1 ∈ S) : pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,hR⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨A,hA,htrace,hp,hrA,a,ha⟩ := three_active_retained_centre_one_block hH hpos hform hcentre
  have hNo := (four_qubit_exactly_twelve_has_three_pairs hUDP hbad hcard).2
  have hC := three_active_complete_card_le_five hrank hcard hNo
  have hR' : 2 < A.rank := hrA.symm ▸ hR
  by_cases hsmall : (threeActiveComplete S).card ≤ 4
  · have h := (three_active_four_term_one_positive (threeActiveComplete S) a hA ha htrace hp hsmall).2.1
    omega
  · obtain ⟨p,hpC,q,hqC,hpq⟩ := exists_anticommuting_complete_of_ge_five hrank hcard (by omega)
    have hne : p ≠ q := fun h => hpq (h ▸ commutationPairing_diag p)
    let f : Fin 1 × Bool ↪ PauliLabel 3 := ⟨fun z => if z.2 then q else p,by
      rintro ⟨i,b⟩ ⟨j,c⟩ he
      have hij : i = j := Subsingleton.elim _ _
      subst j
      cases b <;> cases c
      · rfl
      · exact (hne he).elim
      · exact (hne he.symm).elim
      · rfl⟩
    have h := matched_support_gt_half_dimension (threeActiveComplete S) a hA ha htrace hp hR' 1 f
      (by rintro ⟨i,b⟩; cases b; exacts [hpC,hqC])
      (fun _ => observables_anticommute_of_nonzero_pairing p q hpq)
    norm_num at h
    have hc : ((threeActiveComplete S).card : ℝ) ≤ 5 := by exact_mod_cast hC
    linarith

/-- A possible twelve-omission separation aligns to a single central Z
axis which is itself omitted. -/
theorem four_qubit_twelve_separation_omits_centre_in_aligned_chart {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 12) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) = s q • pauliObservable (e q)) ∧
      (∀ q ∉ e '' S, ∃ p b, threeActiveCentralLabel p b = q) ∧
      (∀ p q, commutationPairing (e p) (e q) = commutationPairing p q) ∧
      threeActiveCentralLabel 0 1 ∉ e '' S := by
  obtain ⟨hr,hspan⟩ := four_qubit_exactly_twelve_rank_six_span_seven hUDP hbad hcard
  obtain ⟨U,e,s,hs,hU,hform,hp⟩ := exists_three_active_clifford_of_span_seven hspan
  refine ⟨U,e,s,hs,hU,hform,hp,?_⟩
  intro hcentre
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hR := (omitted_rank_image_eq e S hp).trans hr
  have hC := (omitted_card_image_eq e S).trans hcard
  have hgood := no_four_qubit_separation_with_retained_centre hUDP' hR hC hform hcentre
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hk : InMeasurementKernel (e '' S) K :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have he := positiveCount_unitary_register U H hH.1 hk.1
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

#print axioms PauliTomography.no_four_qubit_separation_with_retained_centre
#print axioms PauliTomography.four_qubit_twelve_separation_omits_centre_in_aligned_chart
