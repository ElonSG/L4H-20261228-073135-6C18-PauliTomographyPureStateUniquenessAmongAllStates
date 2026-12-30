import RankSixCensusBridge
import RankSixGraphBlocks0
import RankSixGraphBlocks64
import RankSixGraphBlocks128
import RankSixGraphBlocks192

namespace PauliTomography

private theorem allRankSixGraphBlocks_checked (i : Fin 256) : rankSixGraphCheckedBlock i.val = true := by
  have hi := i.isLt
  by_cases h0 : i.val < 64
  · exact rankSixGraphBlocks0_checked ⟨i.val,h0⟩
  · by_cases h64 : i.val < 128
    · let j : Fin 64 := ⟨i.val-64,by omega⟩
      have hEq : j.val + 64 = i.val := by dsimp [j]; omega
      exact hEq ▸ rankSixGraphBlocks64_checked j
    · by_cases h128 : i.val < 192
      · let j : Fin 64 := ⟨i.val-128,by omega⟩
        have hEq : j.val + 128 = i.val := by dsimp [j]; omega
        exact hEq ▸ rankSixGraphBlocks128_checked j
      · let j : Fin 64 := ⟨i.val-192,by omega⟩
        have hEq : j.val + 192 = i.val := by dsimp [j]; omega
        exact hEq ▸ rankSixGraphBlocks192_checked j

/-- The finite certificate covers all 32,768 encoded alternating
six-by-six binary matrices, using a checked kernel witness for the
singular ones and a coordinate permutation for the others. -/
theorem rankSixCensusGraphCoverage_verified : RankSixCensusGraphCoverage :=
  fun code hDet => rankSixCensusGraph_representative code allRankSixGraphBlocks_checked hDet

end PauliTomography

#print axioms PauliTomography.rankSixCensusGraphCoverage_verified
