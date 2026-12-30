import RankSixOrbitSlice19R2M00M64Q000Q128
import RankSixOrbitSlice19R3M00M11Q000Q045
import RankSixOrbitSlice19R3M00M11Q045Q089
import RankSixOrbitSlice19R3M00M11Q089Q128
import RankSixOrbitSlice19R3M11M15Q000Q047
import RankSixOrbitSlice19R3M11M15Q047Q089
import RankSixOrbitSlice19R3M11M15Q089Q128
import RankSixOrbitSlice19R3M15M64Q000Q128

namespace PauliTomography

private def chart19Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart19Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart19Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart19Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 763)
      (1::sixTuttePackedCore) 2 ⟨19,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart19Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart19Rank2Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice19R2M00M64Q000Q128

private def chart19Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,11,0,45⟩,
  ⟨0,11,45,89⟩,
  ⟨0,11,89,128⟩,
  ⟨11,15,0,47⟩,
  ⟨11,15,47,89⟩,
  ⟨11,15,89,128⟩,
  ⟨15,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart19Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart19Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart19Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 763)
      (1::sixTuttePackedCore) 3 ⟨19,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart19Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart19Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart19Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice19R3M00M11Q000Q045
  · exact rankSixOrbitSlice19R3M00M11Q045Q089
  · exact rankSixOrbitSlice19R3M00M11Q089Q128
  · exact rankSixOrbitSlice19R3M11M15Q000Q047
  · exact rankSixOrbitSlice19R3M11M15Q047Q089
  · exact rankSixOrbitSlice19R3M11M15Q089Q128
  · exact rankSixOrbitSlice19R3M15M64Q000Q128

end PauliTomography
