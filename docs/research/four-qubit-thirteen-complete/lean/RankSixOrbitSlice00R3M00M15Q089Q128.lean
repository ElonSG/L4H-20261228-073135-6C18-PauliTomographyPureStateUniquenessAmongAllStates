import RankSixTutteOrbitOutside
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice00R3M00M15Q089Q128 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 656)
      (1 :: sixTuttePackedCore) 3 ⟨0,by decide⟩
      ⟨0,15,89,128⟩ = true := by
  decide +kernel

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice00R3M00M15Q089Q128
