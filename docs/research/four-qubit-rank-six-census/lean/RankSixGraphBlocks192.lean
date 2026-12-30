import RankSixGraphCensus

namespace PauliTomography

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rankSixGraphBlocks192_checked (i : Fin 64) : rankSixGraphCheckedBlock (i.val + 192) = true := by
  fin_cases i <;> decide +kernel

end PauliTomography
