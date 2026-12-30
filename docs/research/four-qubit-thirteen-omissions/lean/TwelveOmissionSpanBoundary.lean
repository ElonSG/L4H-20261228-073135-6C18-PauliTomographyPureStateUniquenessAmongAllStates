import FourQubitRankFourStrengthened
import IdlePauliKernel

namespace PauliTomography

/-- Exactly twelve omissions can separate UDP from UDA on four qubits only
when the omitted commutation form has rank six and the binary span has
rank seven. -/
theorem four_qubit_exactly_twelve_rank_six_span_seven {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 12) :
    (omittedCommutationMatrix S).rank = 6 ∧ Module.finrank (ZMod 2) (omittedBinarySpan S) = 7 := by
  have hr := four_qubit_exactly_twelve_rank_six hUDP hbad hcard
  refine ⟨hr,?_⟩
  rcases rank_six_span_six_or_seven S hr with h | h
  · exact (hbad (no_four_qubit_separation_of_rank_six_span_six hUDP hr h)).elim
  · exact h

end PauliTomography

#print axioms PauliTomography.four_qubit_exactly_twelve_rank_six_span_seven
