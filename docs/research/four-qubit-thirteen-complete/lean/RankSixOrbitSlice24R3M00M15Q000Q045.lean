import RankSixTutteOrbitOutside
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice24R3M00M15Q000Q045 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 1887)
      (1 :: sixTuttePackedCore) 3 ⟨24,by decide⟩
      ⟨0,15,0,45⟩ = true := by
  decide +kernel

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice24R3M00M15Q000Q045
