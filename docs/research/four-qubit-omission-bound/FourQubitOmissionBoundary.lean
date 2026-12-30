import SingleActiveObstruction
import RankFourOmissionExclusion

open Matrix Unitary

namespace PauliTomography

/-- Pairing rank at most two cannot separate UDP from UDA on four
qubits, irrespective of the number of omitted observables. -/
theorem four_qubit_uda_of_udp_of_commutation_rank_le_two {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank ≤ 2) :
    pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨U,e,s,hs,hU,hform⟩ := exists_single_active_clifford (S := S) hrank
  let C := conjStarAlgAut ℂ (RegisterMatrix 4) U
  have hK : InMeasurementKernel (e '' S) (C H) :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hKpos : positiveCount hK.1 = 1 :=
    (positiveCount_unitary_register U H hH.1 hK.1).trans hpos
  exact no_single_active_obstruction ((pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP)
    hform (C H) hK hKpos

/-- Any UDP/UDA separation on the frozen four-qubit Pauli measurements
must omit at least twelve distinct frozen labels. -/
theorem four_qubit_udp_not_uda_support_ge_twelve {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) :
    12 ≤ (omittedLabels S).card := by
  by_contra! hsmall
  have hlow := four_qubit_small_omissions_rank_le_two hUDP hbad (by omega)
  exact hbad (four_qubit_uda_of_udp_of_commutation_rank_le_two hUDP hlow)

end PauliTomography

#print axioms PauliTomography.four_qubit_uda_of_udp_of_commutation_rank_le_two
#print axioms PauliTomography.four_qubit_udp_not_uda_support_ge_twelve
