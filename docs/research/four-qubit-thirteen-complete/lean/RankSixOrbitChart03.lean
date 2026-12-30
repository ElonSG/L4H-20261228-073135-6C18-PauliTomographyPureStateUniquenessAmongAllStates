import RankSixOrbitSlice03R2M00M06Q000Q128
import RankSixOrbitSlice03R2M06M64Q000Q128
import RankSixOrbitSlice03R3M00M15Q000Q045
import RankSixOrbitSlice03R3M00M15Q045Q089
import RankSixOrbitSlice03R3M00M15Q089Q128
import RankSixOrbitSlice03R3M15M64Q000Q128

namespace PauliTomography

private def chart03Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,6,0,128⟩,
  ⟨6,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart03Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart03Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart03Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 662)
      (1::sixTuttePackedCore) 2 ⟨3,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart03Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart03Rank2Parts_covers) _ m n hm
  intro p hp
  simp only [chart03Rank2Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact rankSixOrbitSlice03R2M00M06Q000Q128
  · exact rankSixOrbitSlice03R2M06M64Q000Q128

private def chart03Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,15,0,45⟩,
  ⟨0,15,45,89⟩,
  ⟨0,15,89,128⟩,
  ⟨15,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart03Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart03Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart03Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 662)
      (1::sixTuttePackedCore) 3 ⟨3,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart03Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart03Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart03Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice03R3M00M15Q000Q045
  · exact rankSixOrbitSlice03R3M00M15Q045Q089
  · exact rankSixOrbitSlice03R3M00M15Q089Q128
  · exact rankSixOrbitSlice03R3M15M64Q000Q128

end PauliTomography
