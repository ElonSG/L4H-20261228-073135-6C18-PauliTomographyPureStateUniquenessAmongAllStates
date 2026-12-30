import RankSixOrbitSlice02R2M00M09Q000Q128
import RankSixOrbitSlice02R2M09M64Q000Q128
import RankSixOrbitSlice02R3M00M11Q000Q045
import RankSixOrbitSlice02R3M00M11Q045Q089
import RankSixOrbitSlice02R3M00M11Q089Q128
import RankSixOrbitSlice02R3M11M15Q000Q047
import RankSixOrbitSlice02R3M11M15Q047Q089
import RankSixOrbitSlice02R3M11M15Q089Q128
import RankSixOrbitSlice02R3M15M25Q000Q128
import RankSixOrbitSlice02R3M25M27Q000Q047
import RankSixOrbitSlice02R3M25M27Q047Q093
import RankSixOrbitSlice02R3M25M27Q093Q128
import RankSixOrbitSlice02R3M27M38Q000Q128
import RankSixOrbitSlice02R3M38M39Q000Q054
import RankSixOrbitSlice02R3M38M39Q054Q093
import RankSixOrbitSlice02R3M38M39Q093Q128
import RankSixOrbitSlice02R3M39M64Q000Q128

namespace PauliTomography

private def chart02Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,9,0,128⟩,
  ⟨9,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart02Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart02Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart02Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 659)
      (1::sixTuttePackedCore) 2 ⟨2,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart02Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart02Rank2Parts_covers) _ m n hm
  intro p hp
  simp only [chart02Rank2Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact rankSixOrbitSlice02R2M00M09Q000Q128
  · exact rankSixOrbitSlice02R2M09M64Q000Q128

private def chart02Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,11,0,45⟩,
  ⟨0,11,45,89⟩,
  ⟨0,11,89,128⟩,
  ⟨11,15,0,47⟩,
  ⟨11,15,47,89⟩,
  ⟨11,15,89,128⟩,
  ⟨15,25,0,128⟩,
  ⟨25,27,0,47⟩,
  ⟨25,27,47,93⟩,
  ⟨25,27,93,128⟩,
  ⟨27,38,0,128⟩,
  ⟨38,39,0,54⟩,
  ⟨38,39,54,93⟩,
  ⟨38,39,93,128⟩,
  ⟨39,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart02Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart02Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart02Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 659)
      (1::sixTuttePackedCore) 3 ⟨2,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart02Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart02Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart02Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice02R3M00M11Q000Q045
  · exact rankSixOrbitSlice02R3M00M11Q045Q089
  · exact rankSixOrbitSlice02R3M00M11Q089Q128
  · exact rankSixOrbitSlice02R3M11M15Q000Q047
  · exact rankSixOrbitSlice02R3M11M15Q047Q089
  · exact rankSixOrbitSlice02R3M11M15Q089Q128
  · exact rankSixOrbitSlice02R3M15M25Q000Q128
  · exact rankSixOrbitSlice02R3M25M27Q000Q047
  · exact rankSixOrbitSlice02R3M25M27Q047Q093
  · exact rankSixOrbitSlice02R3M25M27Q093Q128
  · exact rankSixOrbitSlice02R3M27M38Q000Q128
  · exact rankSixOrbitSlice02R3M38M39Q000Q054
  · exact rankSixOrbitSlice02R3M38M39Q054Q093
  · exact rankSixOrbitSlice02R3M38M39Q093Q128
  · exact rankSixOrbitSlice02R3M39M64Q000Q128

end PauliTomography
