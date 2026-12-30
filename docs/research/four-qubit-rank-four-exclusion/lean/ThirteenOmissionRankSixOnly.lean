import RankEightBoundary
import RankFourThreeCentres

open Matrix

namespace PauliTomography

/-- Every four-qubit UDP/UDA separation with thirteen omitted labels
has omitted commutation rank six. -/
theorem four_qubit_exactly_thirteen_rank_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hcard : (omittedLabels S).card = 13) :
    (omittedCommutationMatrix S).rank = 6 := by
  rcases four_qubit_exactly_thirteen_rank_four_or_six hUDP hbad hcard with h4 | h6
  · exact (hbad (four_qubit_uda_of_udp_thirteen_rank_four hUDP hcard h4)).elim
  · exact h6

end PauliTomography

#print axioms PauliTomography.four_qubit_exactly_thirteen_rank_six
