import RankSixOrbitSlice38R2M00M64Q000Q128
import RankSixOrbitSlice38R3M00M64Q000Q128

namespace PauliTomography

private def chart38Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart38Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart38Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart38Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 6014)
      (1::sixTuttePackedCore) 2 ⟨38,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart38Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart38Rank2Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice38R2M00M64Q000Q128

private def chart38Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart38Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart38Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart38Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 6014)
      (1::sixTuttePackedCore) 3 ⟨38,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart38Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart38Rank3Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice38R3M00M64Q000Q128

end PauliTomography
