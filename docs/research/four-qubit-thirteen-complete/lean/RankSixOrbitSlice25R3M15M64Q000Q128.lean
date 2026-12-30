import RankSixTutteOrbitOutside
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice25R3M15M64Q000Q128 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 1916)
      (1 :: sixTuttePackedCore) 3 ⟨25,by decide⟩
      ⟨15,64,0,128⟩ = true := by
  decide +kernel

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice25R3M15M64Q000Q128
