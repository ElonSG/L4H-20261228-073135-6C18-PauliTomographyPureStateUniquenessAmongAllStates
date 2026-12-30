import RankSixOrbitSlice18R2M00M64Q000Q128
import RankSixOrbitSlice18R3M00M11Q000Q045
import RankSixOrbitSlice18R3M00M11Q045Q089
import RankSixOrbitSlice18R3M00M11Q089Q128
import RankSixOrbitSlice18R3M11M15Q000Q047
import RankSixOrbitSlice18R3M11M15Q047Q089
import RankSixOrbitSlice18R3M11M15Q089Q128
import RankSixOrbitSlice18R3M15M64Q000Q128

namespace PauliTomography

private def chart18Rank2Parts : List RankSixOrbitSlice := [
  ⟨0,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart18Rank2Parts_covers : verifyRankSixTutteOrbitSlicesCover chart18Rank2Parts = true := by
  decide +kernel

theorem rankSixOrbitChart18Rank2 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 2) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 762)
      (1::sixTuttePackedCore) 2 ⟨18,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart18Rank2Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart18Rank2Parts_covers) _ m n hm
  intro p hp
  change p ∈ [⟨0,64,0,128⟩] at hp
  have he := List.mem_singleton.mp hp
  subst p
  exact rankSixOrbitSlice18R2M00M64Q000Q128

private def chart18Rank3Parts : List RankSixOrbitSlice := [
  ⟨0,11,0,45⟩,
  ⟨0,11,45,89⟩,
  ⟨0,11,89,128⟩,
  ⟨11,15,0,47⟩,
  ⟨11,15,47,89⟩,
  ⟨11,15,89,128⟩,
  ⟨15,64,0,128⟩]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private theorem chart18Rank3Parts_covers : verifyRankSixTutteOrbitSlicesCover chart18Rank3Parts = true := by
  decide +kernel

theorem rankSixOrbitChart18Rank3 (m n : Fin 64) (hm : (m,n) ∈ rankSixTutteShapes 3) :
    verifyRankSixTutteOrbitShapeAcc List.cons (verifyRankSixPackedTutteLeaf 762)
      (1::sixTuttePackedCore) 3 ⟨18,by decide⟩ m n = true := by
  apply verifyRankSixTutteOrbitShape_of_slices _ _ _ _ _ chart18Rank3Parts
    (verifyRankSixTutteOrbitSlicesCover_sound _ chart18Rank3Parts_covers) _ m n hm
  intro p hp
  simp only [chart18Rank3Parts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rankSixOrbitSlice18R3M00M11Q000Q045
  · exact rankSixOrbitSlice18R3M00M11Q045Q089
  · exact rankSixOrbitSlice18R3M00M11Q089Q128
  · exact rankSixOrbitSlice18R3M11M15Q000Q047
  · exact rankSixOrbitSlice18R3M11M15Q047Q089
  · exact rankSixOrbitSlice18R3M11M15Q089Q128
  · exact rankSixOrbitSlice18R3M15M64Q000Q128

end PauliTomography
