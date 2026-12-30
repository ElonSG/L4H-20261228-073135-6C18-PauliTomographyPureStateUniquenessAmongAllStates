import RankSixTutteOrbitOutside
import RankSixFastFrequency

namespace PauliTomography

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem rankSixOrbitSlice25R3M00M15Q045Q089 :
    verifyRankSixTutteOrbitSliceAcc List.cons (verifyRankSixPackedTutteLeaf 1916)
      (1 :: sixTuttePackedCore) 3 ⟨25,by decide⟩
      ⟨0,15,45,89⟩ = true := by
  decide +kernel

end PauliTomography

#print axioms PauliTomography.rankSixOrbitSlice25R3M00M15Q045Q089
