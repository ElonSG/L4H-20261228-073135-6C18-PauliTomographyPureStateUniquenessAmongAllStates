import RankSixRetainedCentreFourteen

open Matrix Finset Unitary

namespace PauliTomography

/-- At fourteen omissions, any rank-six separation can be aligned to a
single central Z axis and must omit that central observable. -/
theorem four_qubit_fourteen_rank_six_separation_omits_centre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hrank : (omittedCommutationMatrix S).rank = 6) (hcard : (omittedLabels S).card = 14) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) = s q • pauliObservable (e q)) ∧
      (∀ q ∉ e '' S, ∃ p b, threeActiveCentralLabel p b = q) ∧
      (∀ p q, commutationPairing (e p) (e q) = commutationPairing p q) ∧
      threeActiveCentralLabel 0 1 ∉ e '' S := by
  have hspan : Module.finrank (ZMod 2) (omittedBinarySpan S) = 7 := by
    rcases rank_six_span_six_or_seven S hrank with h | h
    · exact (hbad (no_four_qubit_separation_of_rank_six_span_six hUDP hrank h)).elim
    · exact h
  obtain ⟨U,e,s,hs,hu,hform,hpair⟩ := exists_three_active_clifford_of_span_seven hspan
  refine ⟨U,e,s,hs,hu,hform,hpair,?_⟩
  intro hcentre
  have hrank' := (omitted_rank_image_eq e S hpair).trans hrank
  have hcard' := (omitted_card_image_eq e S).trans hcard
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hu S).mpr hUDP
  have hUDA' := no_four_qubit_rank_six_separation_retained_centre_fourteen hUDP' hrank' hcard' hform hcentre
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hK : InMeasurementKernel (e '' S) K := (inMeasurementKernel_signed_unitary_iff U e s hs hu S H).mpr hH
  have hp := positiveCount_unitary_register U H hH.1 hK.1
  have hn : K ≠ 0 := by
    intro h
    have hz := hK.1.eigenvalues_eq_zero_iff.mpr h
    have hcount : positiveCount hK.1 = 0 := by
      unfold positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hz i.val,Pi.zero_apply,lt_self_iff_false] using i.property : False)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia (e '' S)).mp hUDA' _ hK hn).1
  omega

end PauliTomography

#print axioms PauliTomography.four_qubit_fourteen_rank_six_separation_omits_centre
