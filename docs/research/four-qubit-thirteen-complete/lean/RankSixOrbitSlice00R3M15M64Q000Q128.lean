import RankSixTutteOrbitOutside
import RankSixOrbitBlock00R3M15M64
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice00R3M15M64Q000Q128 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 656)
      (1 :: sixTuttePackedCore) 3 ⟨0,by decide⟩
      ⟨15,64,0,128⟩ = true := by
  rw [verifyRankSixTutteOrbitSliceAcc_full]
  exact rankSixOrbitBlock00R3M15M64

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice00R3M15M64Q000Q128
