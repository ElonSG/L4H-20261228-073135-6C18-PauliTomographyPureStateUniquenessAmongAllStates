import RankSixCensusLeafTransport

open Finset

namespace PauliTomography

/-- Relabel an arbitrary bilinear chart pairing by a coordinate
permutation preserving its values. -/
theorem rankSixLeafExclusion_perm_of_pair
    (e : Equiv.Perm (Fin 6)) (T : Finset SixFibreLabel)
    (pair : SixVector → SixVector → ZMod 2)
    (hP : ∀ x y, pair (permuteSix e x) (permuteSix e y) = pair x y)
    (hSelect : ∀ u, selectedSixDirections (T.map (permuteSixLabels e).toEmbedding)
        (permuteSix e u) =
      (selectedSixDirections T u).map (permuteSix e).toEmbedding)
    (h : RankSixLeafExclusion pair (T.map (permuteSixLabels e).toEmbedding)) :
    RankSixLeafExclusion pair T := by
  classical
  let f := permuteSix e
  let U := T.map (permuteSixLabels e).toEmbedding
  have h0 : f.symm 0 = 0 := f.injective ((f.apply_symm_apply 0).trans (permuteSix_zero e).symm)
  have hPair (x y : SixVector) : pair (f.symm x) (f.symm y) = pair x y := by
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
    obtain ⟨y,hy,heq⟩ := mem_map.mp hx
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
    · obtain ⟨p,hp,heq⟩ := mem_map.mp (hwZ i z)
      have hi : p.1 = f.symm (w i) := f.injective ((congrArg Prod.fst heq).trans (f.apply_symm_apply _).symm)
      have hz : p.2 = z := congrArg Prod.snd heq
      exact (Prod.ext hi hz : p = (w' i,z)) ▸ hp


private theorem chartPermute_selected (e : Equiv.Perm (Fin 6))
    (T : Finset SixFibreLabel) (u : SixVector) :
    selectedSixDirections (T.map (permuteSixLabels e).toEmbedding) (permuteSix e u) =
      (selectedSixDirections T u).map (permuteSix e).toEmbedding := by
  classical
  have hd (x y : SixVector) : sixDot (permuteSix e x) (permuteSix e y) = sixDot x y :=
    Equiv.sum_comp e (fun i => x i * y i)
  ext x
  simp only [selectedSixDirections,mem_image,mem_filter,mem_map]
  constructor
  · rintro ⟨p,⟨⟨q,hq,rfl⟩,h0,hz⟩,rfl⟩
    refine ⟨q.1,⟨q,⟨hq,?_,?_⟩,rfl⟩,rfl⟩
    · exact fun h => h0 (by change permuteSix e q.1 = 0; rw [h]; rfl)
    · exact hz.trans (hd u q.1)
  · rintro ⟨_,⟨q,⟨hq,h0,hz⟩,rfl⟩,rfl⟩
    refine ⟨permuteSixLabels e q,⟨⟨q,hq,rfl⟩,?_,?_⟩,rfl⟩
    · exact fun h => h0 ((permuteSix e).injective (h.trans (permuteSix_zero e).symm))
    · exact hz.trans (hd u q.1).symm

/-- An automorphism of the basis graph preserves the chart pairing. -/
theorem rankSixCensusPair_perm (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (x y : SixVector) : rankSixCensusPair code (permuteSix e x) (permuteSix e y) =
      rankSixCensusPair code x y := by
  unfold rankSixCensusPair
  simp_rw [show ∀ i j, (permuteSix e x) i * rankSixCensusMatrix code i j * (permuteSix e y) j =
    x (e i) * rankSixCensusMatrix code (e i) (e j) * y (e j) from
       fun i j => by change x (e i) * _ * y (e j) = _; rw [hEdge i j]]
  simp_rw [show ∀ i, (∑ j, x (e i) * rankSixCensusMatrix code (e i) (e j) * y (e j)) =
      ∑ j, x (e i) * rankSixCensusMatrix code (e i) j * y j from
    fun i => Equiv.sum_comp e (fun j => x (e i) * rankSixCensusMatrix code (e i) j * y j)]
  exact Equiv.sum_comp e (fun i => ∑ j, x i * rankSixCensusMatrix code i j * y j)

theorem rankSixCensusLeaf_perm_of_automorphism (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (T : Finset SixFibreLabel)
    (h : RankSixLeafExclusion (rankSixCensusPair code) (T.map (permuteSixLabels e).toEmbedding)) :
    RankSixLeafExclusion (rankSixCensusPair code) T :=
  rankSixLeafExclusion_perm_of_pair e T _ (rankSixCensusPair_perm code e hEdge)
    (chartPermute_selected e T) h

end PauliTomography

#print axioms PauliTomography.rankSixCensusLeaf_perm_of_automorphism
