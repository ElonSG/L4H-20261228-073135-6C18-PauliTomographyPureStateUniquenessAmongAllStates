import RankSixTuttePackedShapes
import RankSixTutteOrbitTransport

open Finset Matrix

namespace PauliTomography

theorem rankSixPermute_matrix_action (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (x : SixVector) :
    rankSixCensusMatrix code *ᵥ permuteSix e x =
      permuteSix e (rankSixCensusMatrix code *ᵥ x) := by
  funext i
  change (∑ j, rankSixCensusMatrix code i j * x (e j)) =
    ∑ j, rankSixCensusMatrix code (e i) j * x j
  simp_rw [hEdge i]
  exact Equiv.sum_comp e (fun j => rankSixCensusMatrix code (e i) j * x j)

theorem rankSixPermute_sixDot (e : Equiv.Perm (Fin 6)) (x y : SixVector) :
    sixDot (permuteSix e x) (permuteSix e y) = sixDot x y :=
  Equiv.sum_comp e (fun i => x i * y i)

private theorem rankSixPermuteCore (e : Equiv.Perm (Fin 6)) :
    rankSixCoreOmissions.map (permuteSixLabels e).toEmbedding = rankSixCoreOmissions := by
  have unit (i : Fin 6) : permuteSix e (sixUnit i) = sixUnit (e.symm i) := by
    funext j
    simp [permuteSix,sixUnit,Pi.single_apply,Equiv.eq_symm_apply]
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨e.symm i,mem_univ _,Prod.ext (unit i).symm rfl⟩
  · intro hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    refine mem_map.mpr ⟨(sixUnit (e i),0),mem_image_of_mem _ (mem_univ (e i)),?_⟩
    apply Prod.ext
    · change permuteSix e (sixUnit (e i)) = _
      rw [unit,Equiv.symm_apply_apply]
    · rfl

private theorem rankSixPermute_zero_ne (e : Equiv.Perm (Fin 6))
    (x : SixVector) : permuteSix e x ≠ 0 ↔ x ≠ 0 := by
  exact ⟨fun h hx => h (hx ▸ permuteSix_zero e),
    fun h hx => h ((permuteSix e).injective (hx.trans (permuteSix_zero e).symm))⟩

theorem rankSixPermute_tupleSpace {k : Nat} (e : Equiv.Perm (Fin 6))
    (v : Fin k → SixVector) :
    rankSixTupleSpace (fun i => permuteSix e (v i)) =
      (rankSixTupleSpace v).map (permuteSix e).toEmbedding := by
  have commute (c : Fin k → ZMod 2) :
      (∑ i, c i • permuteSix e (v i)) = permuteSix e (∑ i, c i • v i) := by
    funext j
    change (∑ i, c i • permuteSix e (v i)) j = (∑ i, c i • v i) (e j)
    simp only [Finset.sum_apply]
    rfl
  ext x
  simp only [rankSixTupleSpace,mem_image,mem_univ,true_and,mem_map,commute]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,⟨c,rfl⟩,rfl⟩
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨c,rfl⟩

theorem rankSixPermute_tupleOutside {k : Nat} (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (v : Fin k → SixVector) (x : SixVector) :
    rankSixTupleOutside code (fun i => permuteSix e (v i)) (permuteSix e x) =
      rankSixTupleOutside code v x := by
  simp only [rankSixTupleOutside,rankSixCensusPair_perm code e hEdge]

set_option maxHeartbeats 1000000 in
private theorem rankSixPermute_tutteCounts {k : Nat} (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (v : Fin k → SixVector) (E : Finset SixFibreLabel) :
    rankSixTutteCounts code (fun i => permuteSix e (v i)) (E.map (permuteSixLabels e).toEmbedding) =
      rankSixTutteCounts code v E := by
  let p := (permuteSixLabels e).toEmbedding
  have hUnion : rankSixCoreOmissions ∪ E.map p = (rankSixCoreOmissions ∪ E).map p := by
    rw [Finset.map_union,rankSixPermuteCore]
  have hIn (F : Finset SixFibreLabel) :
      ((F.map p).filter fun q => q.1 ∈ rankSixTupleSpace (fun i => permuteSix e (v i))).card =
        (F.filter fun q => q.1 ∈ rankSixTupleSpace v).card := by
    rw [Finset.filter_map,Finset.card_map]
    apply congrArg Finset.card
    ext q
    simp only [mem_filter,Function.comp_def,rankSixPermute_tupleSpace,mem_map]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y,hy,hEq⟩
      have : y = q.1 := (permuteSix e).injective hEq
      exact this ▸ hy
    · exact fun h => ⟨q.1,h,rfl⟩
  have hOut (F : Finset SixFibreLabel) :
      ((F.map p).filter fun q => rankSixTupleOutside code (fun i => permuteSix e (v i)) q.1 = true).card =
        (F.filter fun q => rankSixTupleOutside code v q.1 = true).card := by
    rw [Finset.filter_map,Finset.card_map]
    apply congrArg Finset.card
    ext q
    simp only [mem_filter,Function.comp_def]
    change (q ∈ F ∧ rankSixTupleOutside code (fun i => permuteSix e (v i)) (permuteSix e q.1) = true) ↔ _
    rw [rankSixPermute_tupleOutside code e hEdge]
  unfold rankSixTutteCounts
  change ((Finset.filter _ (rankSixCoreOmissions ∪ E.map p)).card,
    (Finset.filter _ (rankSixCoreOmissions ∪ E.map p)).card,_) = _
  rw [hUnion,hIn,hOut,hOut]

theorem rankSixPermute_tupleRegion {k : Nat} (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (v : Fin k → SixVector) (E : Finset SixFibreLabel) (h : RankSixTupleRegion code v E) :
    RankSixTupleRegion code (fun i => permuteSix e (v i)) (E.map (permuteSixLabels e).toEmbedding) := by
  refine ⟨?_,fun i j => ?_,?_⟩
  · rw [rankSixPermute_tupleSpace,Finset.card_map]
    exact h.1
  · exact (rankSixCensusPair_perm code e hEdge _ _).trans (h.2.1 i j)
  · rw [rankSixPermute_tutteCounts code e hEdge]
    exact h.2.2

theorem rankSixPermute_extraLabels (e : Equiv.Perm (Fin 6))
    (E : Finset SixFibreLabel) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions) :
    (∀ q ∈ E.map (permuteSixLabels e).toEmbedding, q.1 ≠ 0) ∧
    Disjoint (E.map (permuteSixLabels e).toEmbedding) rankSixCoreOmissions ∧
    (insert (0,1) (rankSixCoreOmissions ∪ E)).map (permuteSixLabels e).toEmbedding =
      insert (0,1) (rankSixCoreOmissions ∪ E.map (permuteSixLabels e).toEmbedding) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hq
    exact (rankSixPermute_zero_ne e x.1).mpr (h0 _ hx)
  · rw [← rankSixPermuteCore e]
    exact (Finset.disjoint_map _).mpr hDisjoint
  · rw [Finset.map_insert,Finset.map_union,rankSixPermuteCore]
    rfl

theorem rankSixHasFivePairs_perm_back (code : Nat) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix code i j = rankSixCensusMatrix code (e i) (e j))
    (T : Finset SixFibreLabel)
    (h : RankSixHasFivePairs (rankSixCensusPair code) (T.map (permuteSixLabels e).toEmbedding)) :
    RankSixHasFivePairs (rankSixCensusPair code) T := by
  obtain ⟨f,hf,hP⟩ := h
  let p := permuteSixLabels e
  let g := f.trans p.symm.toEmbedding
  have hfg (i : Fin 5 × Bool) : p (g i) = f i := p.apply_symm_apply (f i)
  refine ⟨g,fun i => ?_,fun i => ?_⟩
  · have hh := hf i
    rw [← hfg i] at hh
    exact (mem_map' p.toEmbedding).mp hh
  · have hp := hP i
    rw [← hfg (i,false),← hfg (i,true)] at hp
    exact fun hz => hp ((rankSixCensusPair_perm code e hEdge _ _).trans hz)

end PauliTomography

#print axioms PauliTomography.rankSixPermute_tupleRegion
#print axioms PauliTomography.rankSixHasFivePairs_perm_back
