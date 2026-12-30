import RankSixTutteOrbitOutside
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice17R3M00M15Q000Q045 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 761)
      (1 :: sixTuttePackedCore) 3 ⟨17,by decide⟩
      ⟨0,15,0,45⟩ = true := by
  decide +kernel

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice17R3M00M15Q000Q045
