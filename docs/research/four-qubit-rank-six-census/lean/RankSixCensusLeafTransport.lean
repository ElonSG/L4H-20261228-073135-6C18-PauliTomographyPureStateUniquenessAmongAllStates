import RankSixCensusBridge
import RankSixNormalizedExclusion

open Finset

namespace PauliTomography

theorem permuteSix_zero (e : Equiv.Perm (Fin 6)) : permuteSix e 0 = 0 := rfl

theorem rank_six_census_leaf_transport (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (e : Equiv.Perm (Fin 6)) (T U : Finset SixFibreLabel)
    (pair : SixVector → SixVector → ZMod 2)
    (hP : ∀ x y, pair (permuteSix e x) (permuteSix e y) = rankSixChartPairing B x y)
    (hSupport : T.map (permuteSixLabels e).toEmbedding = U)
    (hSelect : ∀ u, selectedSixDirections U (permuteSix e u) =
      (selectedSixDirections T u).map (permuteSix e).toEmbedding)
    (h : RankSixLeafExclusion pair U) :
    RankSixLeafExclusion (rankSixChartPairing B) T := by
  classical
  let f := permuteSix e
  have h0 : f.symm 0 = 0 := f.injective ((f.apply_symm_apply 0).trans (permuteSix_zero e).symm)
  have hPair (x y : SixVector) : rankSixChartPairing B (f.symm x) (f.symm y) = pair x y := by
    rw [← hP]
    exact congrArg₂ pair (f.apply_symm_apply x) (f.apply_symm_apply y)
  have hSel (u : SixVector) : selectedSixDirections U u =
      (selectedSixDirections T (f.symm u)).map f.toEmbedding := by
    have hh := hSelect (f.symm u)
    change selectedSixDirections U (f (f.symm u)) = _ at hh
    rwa [f.apply_symm_apply] at hh
  have hMem (u x : SixVector) (hx : x ∈ selectedSixDirections U u) :
      f.symm x ∈ selectedSixDirections T (f.symm u) := by
    rw [hSel] at hx
    have h := mem_map.mp hx
    obtain ⟨y,hy,heq⟩ := h
    have hEq : y = f.symm x := ((f.symm_apply_apply y).symm.trans (congrArg f.symm heq))
    exact hEq ▸ hy
  have hCard (u : SixVector) :
      (selectedSixDirections U u).card = (selectedSixDirections T (f.symm u)).card := by
    rw [hSel,card_map]
  rcases h with ⟨u,hu⟩ | ⟨u,k,g,hk,hg,hp,q,r,hq,hr,hNot,hCross⟩ |
    ⟨w,hw,hw0,hws,hwp,hwZ⟩
  · left
    refine ⟨f.symm u,?_⟩
    unfold rankSixGoodFrequency
    rw [rankSixGoodFrequency,hSel,card_map,permuteSix_sum] at hu
    rcases hu with ⟨hLen,hLen' | hNZ⟩
    · exact ⟨hLen,Or.inl hLen'⟩
    · refine ⟨hLen,Or.inr (fun he => ?_)⟩
      apply hNZ
      rw [he,permuteSix_zero]
  · right
    left
    refine ⟨f.symm u,k,g.trans f.symm.toEmbedding,(hCard u).symm.trans hk,
      fun i => hMem _ _ (hg i),fun i => ?_,
      f.symm q,f.symm r,hMem _ _ hq,hMem _ _ hr,fun i h => hNot i (f.symm.injective h),?_⟩
    · exact (hPair _ _).symm ▸ hp i
    · exact (hPair _ _).symm ▸ hCross
  · right
    right
    let w' := f.symm ∘ w
    refine ⟨w',f.symm.injective.comp hw,fun i h => hw0 i (f.symm.injective (h.trans h0.symm)),?_,
      fun i j => (hPair _ _).trans (hwp i j),fun i z => ?_⟩
    · apply f.injective
      rw [permuteSix_zero]
      have hDirect : f (∑ i, w' i) = ∑ i, f (w' i) := by
        funext t
        change (∑ i, w' i) (e t) = (∑ i, f (w' i)) t
        rw [Finset.sum_apply,Finset.sum_apply]
        rfl
      rw [hDirect]
      simp only [w',Function.comp_apply,f.apply_symm_apply]
      exact hws
    · have hm := hwZ i z
      rw [← hSupport] at hm
      obtain ⟨p,hp,heq⟩ := mem_map.mp hm
      have hi : p.1 = f.symm (w i) := f.injective ((congrArg Prod.fst heq).trans (f.apply_symm_apply _).symm)
      have hz : p.2 = z := congrArg Prod.snd heq
      exact (Prod.ext hi hz : p = (w' i,z)) ▸ hp

end PauliTomography

#print axioms PauliTomography.rank_six_census_leaf_transport
