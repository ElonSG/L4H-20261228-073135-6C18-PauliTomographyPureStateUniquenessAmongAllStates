import RankSixTutteOrbitSearch
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitBlock00R2M00M64 :
    verifyRankSixTutteOrbitGraphRangeAcc List.cons (verifyRankSixPackedTutteLeaf 656)
      (1 :: sixTuttePackedCore) 2 ⟨0,by decide⟩ 0 64 = true := by
  decide +kernel

end PauliTomography

#print axioms PauliTomography.rankSixOrbitBlock00R2M00M64
