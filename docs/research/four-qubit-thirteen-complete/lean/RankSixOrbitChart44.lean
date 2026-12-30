import RankSixOrbitSlice44R2M00M64Q000Q128
import RankSixOrbitSlice44R3M00M64Q000Q128

namespace PauliTomography

private def chart44Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart44Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart44Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart44Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 8157)
      (1::sixTuttePackedCore) 2 ⟨44,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart44Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart44Rank2Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice44R2M00M64Q000Q128

private def chart44Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart44Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart44Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart44Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 8157)
      (1::sixTuttePackedCore) 3 ⟨44,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart44Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart44Rank3Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice44R3M00M64Q000Q128

end PauliTomography
