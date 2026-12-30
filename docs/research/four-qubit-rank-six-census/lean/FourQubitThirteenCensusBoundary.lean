import RankSixCensusCompleteness
import RankSixGraphCoverage
import ThirteenOmissionRankSixOnly

open Matrix Unitary

namespace PauliTomography

/-- Once the normalized leaf statement is proved, the frozen four-qubit
predicates satisfy UDP implies UDA whenever at most thirteen labels are
omitted. The graph reduction and all physical transport are internal. -/
theorem four_qubit_uda_of_udp_at_most_thirteen_of_census
    (hLeaves : RankSixCensusLeafCoverage) {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card ≤ 13) : pauliUDA S := by
  by_contra hBad
  have hExact := le_antisymm hCard (four_qubit_udp_not_uda_support_ge_thirteen hUDP hBad)
  have hRank := four_qubit_exactly_thirteen_rank_six hUDP hBad hExact
  obtain ⟨U,e,s,hs,hu,hForm,hPair,hCentre⟩ :=
    four_qubit_thirteen_rank_six_separation_omits_centre hUDP hBad hRank hCard
  have hAligned := rank_six_aligned_uda_of_census rankSixCensusGraphCoverage_verified hLeaves
    ((pauliUDP_signed_unitary_iff U e s hs hu S).mpr hUDP)
    ((omitted_rank_image_eq e S hPair).trans hRank)
    ((omitted_card_image_eq e S).trans hExact) hForm hCentre
  obtain ⟨H,hH,hPos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hBad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hK : InMeasurementKernel (e '' S) K :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hu S H).mpr hH
  have hPosK := positiveCount_unitary_register U H hH.1 hK.1
  have hNe : K ≠ 0 := by
    intro hZero
    have hEigen := hK.1.eigenvalues_eq_zero_iff.mpr hZero
    have hCount : positiveCount hK.1 = 0 := by
      change Fintype.card {i // 0 < hK.1.eigenvalues i} = 0
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hEigen i.val,Pi.zero_apply,lt_self_iff_false]
        using i.property : False)⟩
    omega
  have hBound := ((pauliUDA_iff_inertia (e '' S)).mp hAligned _ hK hNe).1
  omega

end PauliTomography

#print axioms PauliTomography.four_qubit_uda_of_udp_at_most_thirteen_of_census
