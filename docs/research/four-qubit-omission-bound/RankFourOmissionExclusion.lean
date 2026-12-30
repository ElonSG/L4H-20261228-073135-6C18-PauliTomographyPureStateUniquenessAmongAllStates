import OmissionRankFourBoundary
import AmbientCentralPair

open Matrix Finset

namespace PauliTomography

/-- Every four-qubit UDP/UDA separation with omitted commutation rank
four needs at least twelve omissions, for any dimension of the omitted span. -/
theorem four_qubit_support_ge_twelve_of_commutation_rank_four {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hrank : (omittedCommutationMatrix S).rank = 4) :
    12 ≤ (omittedLabels S).card := by
  by_cases hspan : 6 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)
  · exact four_qubit_support_ge_twelve_of_rank_four_and_span hUDP hbad hrank hspan
  · by_contra! hcard
    obtain ⟨a,b,ha,hb,hab,hpair,hcomm⟩ := exists_central_pair_of_small_span S (by omega)
    exact hbad (pauliUDA_of_udp_rank_four_with_central_pair hUDP hrank.ge
      (no_three_original_pairs_of_le_eleven hUDP hbad (by omega)) a b ha hb hab hpair hcomm)

/-- At most eleven omissions leave only the rank-zero and rank-two
commutation cases for a four-qubit UDP/UDA separation. -/
theorem four_qubit_small_omissions_rank_le_two {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card ≤ 11) :
    (omittedCommutationMatrix S).rank ≤ 2 := by
  have hhigh : (omittedCommutationMatrix S).rank < 6 := by
    by_contra! hr
    have ht := four_qubit_support_ge_twelve_of_commutation_rank_ge_six hUDP hbad hr
    omega
  obtain ⟨k,hk⟩ := omitted_commutation_rank_even S
  by_contra! h
  have ht := four_qubit_support_ge_twelve_of_commutation_rank_four hUDP hbad (by omega)
  omega

end PauliTomography

#print axioms PauliTomography.four_qubit_support_ge_twelve_of_commutation_rank_four
#print axioms PauliTomography.four_qubit_small_omissions_rank_le_two
