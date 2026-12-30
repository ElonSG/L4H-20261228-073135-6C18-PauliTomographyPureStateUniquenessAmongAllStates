import RankSixTutteOrbitOutside
import RankSixOrbitBlock00R2M00M64
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice00R2M00M64Q000Q128 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 656)
      (1 :: sixTuttePackedCore) 2 ⟨0,by decide⟩
      ⟨0,64,0,128⟩ = true := by
  rw [verifyRankSixTutteOrbitSliceAcc_full]
  exact rankSixOrbitBlock00R2M00M64

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice00R2M00M64Q000Q128
