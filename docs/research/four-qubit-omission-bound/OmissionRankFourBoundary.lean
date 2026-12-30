import FourQubitRankFourClifford
import OmittedRadical
import ElevenOmissionRank

open Matrix Finset

namespace PauliTomography

theorem no_three_original_pairs_of_le_eleven {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card ≤ 11) :
    ¬∃ f : Fin 3 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  rintro ⟨f,hf,hpair⟩
  obtain ⟨H,hH,hpos,hr,hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
  have h12 :=
    four_qubit_support_ge_twelve_of_three_pairs (omittedLabels S)
      (fun q => (observableCoordinate H q).re) hH.1 hform hH.2.1 hpos hr f
      (fun u => mem_omittedLabels.mpr (hf u))
      (fun i => observables_anticommute_of_nonzero_pairing _ _ (hpair i))
  omega

/-- For rank four, a span of dimension at least six excludes every UDP/UDA
separation with at most eleven omitted frozen Pauli observables. -/
theorem four_qubit_support_ge_twelve_of_rank_four_and_span {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hrank : (omittedCommutationMatrix S).rank = 4)
    (hspan : 6 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)) :
    12 ≤ (omittedLabels S).card := by
  by_contra! hcard
  obtain ⟨a,b,ha,hb,hab,hpair,hcomm⟩ := exists_central_pair_of_rank_gap S (by omega)
  exact hbad (pauliUDA_of_udp_rank_four_with_central_pair hUDP hrank.ge
    (no_three_original_pairs_of_le_eleven hUDP hbad (by omega)) a b ha hb hab hpair hcomm)

/-- A four-qubit UDP/UDA separation with fewer than twelve omitted
labels either has pairing rank at most two or spans at most five labels'
worth of binary directions. -/
theorem four_qubit_small_omissions_rank_or_span {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S)
    (hcard : (omittedLabels S).card ≤ 11) :
    (omittedCommutationMatrix S).rank ≤ 2 ∨ Module.finrank (ZMod 2) (omittedBinarySpan S) ≤ 5 := by
  have hhigh : (omittedCommutationMatrix S).rank < 6 := by
    by_contra! hr
    have ht := four_qubit_support_ge_twelve_of_commutation_rank_ge_six hUDP hbad hr
    omega
  obtain ⟨k,hk⟩ := omitted_commutation_rank_even S
  by_cases hr : (omittedCommutationMatrix S).rank ≤ 2
  · exact Or.inl hr
  · right
    by_contra! hs
    have ht := four_qubit_support_ge_twelve_of_rank_four_and_span hUDP hbad (by omega) hs
    omega

end PauliTomography

#print axioms PauliTomography.four_qubit_support_ge_twelve_of_rank_four_and_span
#print axioms PauliTomography.four_qubit_small_omissions_rank_or_span
