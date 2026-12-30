import RankSixOrbitSlice01R2M00M17Q000Q128
import RankSixOrbitSlice01R2M17M64Q000Q128
import RankSixOrbitSlice01R3M00M15Q000Q045
import RankSixOrbitSlice01R3M00M15Q045Q089
import RankSixOrbitSlice01R3M00M15Q089Q128
import RankSixOrbitSlice01R3M15M21Q000Q128
import RankSixOrbitSlice01R3M21M23Q000Q047
import RankSixOrbitSlice01R3M21M23Q047Q093
import RankSixOrbitSlice01R3M21M23Q093Q128
import RankSixOrbitSlice01R3M23M64Q000Q128

namespace PauliTomography

private def chart01Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,17,0,128⟩,
  ⟨17,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart01Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart01Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart01Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 657)
      (1::sixTuttePackedCore) 2 ⟨1,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart01Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart01Rank2Parts_covers) _ m n hm
  intro p hp
  simp only [chart01Rank2Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact rankSixOrbitSlice01R2M00M17Q000Q128
  · exact rankSixOrbitSlice01R2M17M64Q000Q128

private def chart01Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,15,0,45⟩,
  ⟨0,15,45,89⟩,
  ⟨0,15,89,128⟩,
  ⟨15,21,0,128⟩,
  ⟨21,23,0,47⟩,
  ⟨21,23,47,93⟩,
  ⟨21,23,93,128⟩,
  ⟨23,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart01Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart01Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart01Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 657)
      (1::sixTuttePackedCore) 3 ⟨1,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart01Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart01Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart01Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice01R3M00M15Q000Q045
  · exact rankSixOrbitSlice01R3M00M15Q045Q089
  · exact rankSixOrbitSlice01R3M00M15Q089Q128
  · exact rankSixOrbitSlice01R3M15M21Q000Q128
  · exact rankSixOrbitSlice01R3M21M23Q000Q047
  · exact rankSixOrbitSlice01R3M21M23Q047Q093
  · exact rankSixOrbitSlice01R3M21M23Q093Q128
  · exact rankSixOrbitSlice01R3M23M64Q000Q128

end PauliTomography
