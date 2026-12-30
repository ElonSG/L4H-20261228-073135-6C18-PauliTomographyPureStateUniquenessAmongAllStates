import RankSixOrbitSlice15R2M00M64Q000Q128
import RankSixOrbitSlice15R3M00M15Q000Q045
import RankSixOrbitSlice15R3M00M15Q045Q089
import RankSixOrbitSlice15R3M00M15Q089Q128
import RankSixOrbitSlice15R3M15M64Q000Q128

namespace PauliTomography

private def chart15Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart15Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart15Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart15Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 759)
      (1::sixTuttePackedCore) 2 ⟨15,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart15Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart15Rank2Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice15R2M00M64Q000Q128

private def chart15Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,15,0,45⟩,
  ⟨0,15,45,89⟩,
  ⟨0,15,89,128⟩,
  ⟨15,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart15Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart15Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart15Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 759)
      (1::sixTuttePackedCore) 3 ⟨15,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart15Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart15Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart15Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice15R3M00M15Q000Q045
  · exact rankSixOrbitSlice15R3M00M15Q045Q089
  · exact rankSixOrbitSlice15R3M00M15Q089Q128
  · exact rankSixOrbitSlice15R3M15M64Q000Q128

end PauliTomography
