import RankSixOrbitSlice12R2M00M09Q000Q128
import RankSixOrbitSlice12R2M09M64Q000Q128
import RankSixOrbitSlice12R3M00M11Q000Q045
import RankSixOrbitSlice12R3M00M11Q045Q089
import RankSixOrbitSlice12R3M00M11Q089Q128
import RankSixOrbitSlice12R3M11M15Q000Q047
import RankSixOrbitSlice12R3M11M15Q047Q089
import RankSixOrbitSlice12R3M11M15Q089Q128
import RankSixOrbitSlice12R3M15M21Q000Q128
import RankSixOrbitSlice12R3M21M23Q000Q047
import RankSixOrbitSlice12R3M21M23Q047Q093
import RankSixOrbitSlice12R3M21M23Q093Q128
import RankSixOrbitSlice12R3M23M64Q000Q128

namespace PauliTomography

private def chart12Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,9,0,128⟩,
  ⟨9,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart12Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart12Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart12Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 701)
      (1::sixTuttePackedCore) 2 ⟨12,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart12Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart12Rank2Parts_covers) _ m n hm
  intro p hp
  simp only [chart12Rank2Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact rankSixOrbitSlice12R2M00M09Q000Q128
  · exact rankSixOrbitSlice12R2M09M64Q000Q128

private def chart12Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,11,0,45⟩,
  ⟨0,11,45,89⟩,
  ⟨0,11,89,128⟩,
  ⟨11,15,0,47⟩,
  ⟨11,15,47,89⟩,
  ⟨11,15,89,128⟩,
  ⟨15,21,0,128⟩,
  ⟨21,23,0,47⟩,
  ⟨21,23,47,93⟩,
  ⟨21,23,93,128⟩,
  ⟨23,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart12Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart12Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart12Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 701)
      (1::sixTuttePackedCore) 3 ⟨12,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart12Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart12Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart12Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice12R3M00M11Q000Q045
  · exact rankSixOrbitSlice12R3M00M11Q045Q089
  · exact rankSixOrbitSlice12R3M00M11Q089Q128
  · exact rankSixOrbitSlice12R3M11M15Q000Q047
  · exact rankSixOrbitSlice12R3M11M15Q047Q089
  · exact rankSixOrbitSlice12R3M11M15Q089Q128
  · exact rankSixOrbitSlice12R3M15M21Q000Q128
  · exact rankSixOrbitSlice12R3M21M23Q000Q047
  · exact rankSixOrbitSlice12R3M21M23Q047Q093
  · exact rankSixOrbitSlice12R3M21M23Q093Q128
  · exact rankSixOrbitSlice12R3M23M64Q000Q128

end PauliTomography
