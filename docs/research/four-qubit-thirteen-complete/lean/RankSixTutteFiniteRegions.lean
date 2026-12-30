import RankSixTutteGeometry

open Finset Matrix Module

namespace PauliTomography

/-- A vector is in the finite space if it is one of the linear
combinations of the supplied coordinate vectors. -/
def rankSixTupleSpace {k : Nat} (v : Fin k → SixVector) : Finset SixVector :=
  (univ : Finset (Fin k → ZMod 2)).image fun c => ∑ i, c i • v i

/-- Orthogonality to the space can be checked on its supplied generators. -/
def rankSixTupleOutside {k : Nat} (code : Nat) (v : Fin k → SixVector) (x : SixVector) : Bool :=
  (List.finRange k).any fun i => decide (rankSixCensusPair code (v i) x ≠ 0)

private theorem rankSixTupleSpace_has_basis (W : Submodule (ZMod 2) SixVector)
    {k : Nat} (hW : finrank (ZMod 2) W = k) :
    ∃ v : Fin k → SixVector, (∀ x, x ∈ rankSixTupleSpace v ↔ x ∈ W) ∧
      ∀ code x, rankSixTupleOutside code v x = true ↔ x ∉ (rankSixCensusBilin code).orthogonal W := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 2) W hW
  let v (i : Fin k) : SixVector := (b i).val
  have hSpan (x : W) : ∑ i, b.repr x i • v i = x.val := by
    have h := congrArg (fun y : W => y.val) (b.sum_repr x)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using h
  refine ⟨v,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c,_,rfl⟩ := mem_image.mp hx
      exact W.sum_mem (fun i _ => W.smul_mem (c i) (b i).property)
    · intro hx
      exact mem_image.mpr ⟨fun i => b.repr ⟨x,hx⟩ i,mem_univ _,hSpan ⟨x,hx⟩⟩
  · intro code x
    rw [rankSixTupleOutside,List.any_eq_true]
    simp only [List.mem_finRange,true_and,decide_eq_true_eq,LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro ⟨i,hi⟩ h
      exact hi ((rankSixCensusBilin_apply _ _ _).symm ▸ h (v i) (b i).property)
    · intro hx
      by_contra! h
      apply hx
      intro y hy
      change rankSixCensusBilin code (⟨y,hy⟩ : W).val x = 0
      rw [← hSpan ⟨y,hy⟩,LinearMap.BilinForm.sum_left]
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.BilinForm.smul_left,rankSixCensusBilin_apply,(h i),mul_zero]

/-- Numeric counts of all labels in the generated space, all labels
outside its orthogonal complement, and additional labels outside the
complement. -/
def rankSixTutteCounts {k : Nat} (code : Nat) (v : Fin k → SixVector)
    (E : Finset SixFibreLabel) : Nat × Nat × Nat :=
  let F := rankSixCoreOmissions ∪ E
  let inSpace := rankSixTupleSpace v
  ((F.filter fun q => q.1 ∈ inSpace).card,
    (F.filter fun q => rankSixTupleOutside code v q.1 = true).card,
    (E.filter fun q => rankSixTupleOutside code v q.1 = true).card)

/-- A finite description of the four regions determined by the Tutte
defect. The small dimension keeps the supplied tuple enumerable. -/
def RankSixTupleRegion {k : Nat} (code : Nat) (v : Fin k → SixVector)
    (E : Finset SixFibreLabel) : Prop :=
  (rankSixTupleSpace v).card = 2 ^ k ∧
    (∀ i j, rankSixCensusPair code (v i) (v j) = 0) ∧
    let (inside,outside,outsideExtra) := rankSixTutteCounts code v E
    (k = 2 ∧ ((outside ≤ 2 ∧ inside ≥ 5 ∧ outsideExtra = 0) ∨
      (outside ≤ 3 ∧ inside ≥ 6 ∧ outsideExtra ≤ 1))) ∨
    (k = 3 ∧ outsideExtra ≤ 1 ∧
      ((outside ≤ 3 ∧ inside ≥ 9) ∨ (outside ≤ 4 ∧ inside ≥ 8)))

private theorem set_filter_card {α : Type*} [DecidableEq α] (F : Finset α)
    (P : α → Prop) [DecidablePred P] :
    {x ∈ (F : Set α) | P x}.ncard = (F.filter P).card := by
  have h : {x ∈ (F : Set α) | P x} = ((F.filter P : Finset α) : Set α) := by
    ext x
    simp
  rw [h,Set.ncard_coe_finset]

private theorem tuple_region_of_basis (code : Nat) (E : Finset SixFibreLabel)
    (W : Submodule (ZMod 2) SixVector) (hIso : W ≤ (rankSixCensusBilin code).orthogonal W)
    {k : Nat} (hDim : finrank (ZMod 2) W = k)
    (Q : Nat → Nat → Nat → Prop)
    (hQ : Q {q ∈ ((rankSixCoreOmissions ∪ E : Finset SixFibreLabel) : Set SixFibreLabel) |
        q.1 ∈ W}.ncard
      {q ∈ ((rankSixCoreOmissions ∪ E : Finset SixFibreLabel) : Set SixFibreLabel) |
        q.1 ∉ (rankSixCensusBilin code).orthogonal W}.ncard
      {q ∈ (E : Set SixFibreLabel) | q.1 ∉ (rankSixCensusBilin code).orthogonal W}.ncard) :
    ∃ v : Fin k → SixVector,
      (rankSixTupleSpace v).card = 2 ^ k ∧
      (∀ i j, rankSixCensusPair code (v i) (v j) = 0) ∧
      let (inside,outside,outsideExtra) := rankSixTutteCounts code v E
      Q inside outside outsideExtra := by
  classical
  obtain ⟨v,hW,hO⟩ := rankSixTupleSpace_has_basis W hDim
  have hSpace : ((rankSixTupleSpace v : Finset SixVector) : Set SixVector) = W := by
    ext x
    exact hW x
  have hv (i : Fin k) : v i ∈ W := by
    apply (hW _).mp
    exact mem_image.mpr ⟨Pi.single i 1,mem_univ _, by simp [Pi.single_apply]⟩
  have hc : (rankSixTupleSpace v).card = 2 ^ k := by
    let _ : Fintype W := Fintype.ofFinite W
    rw [← Set.ncard_coe_finset,hSpace,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact congrArg (2 ^ ·) hDim
  refine ⟨v,hc,fun i j => rankSixCensusBilin_apply _ _ _ ▸ hIso (hv j) _ (hv i),?_⟩
  simp only [rankSixTutteCounts]
  have hIn :
      {q ∈ ((rankSixCoreOmissions ∪ E : Finset SixFibreLabel) : Set SixFibreLabel) |
        q.1 ∈ W} = {q ∈ ((rankSixCoreOmissions ∪ E : Finset SixFibreLabel) : Set SixFibreLabel) |
        q.1 ∈ rankSixTupleSpace v} := by
    ext q
    exact and_congr_right fun _ => (hW q.1).symm
  have hOut (F : Finset SixFibreLabel) :
      {q ∈ (F : Set SixFibreLabel) | q.1 ∉ (rankSixCensusBilin code).orthogonal W} =
      {q ∈ (F : Set SixFibreLabel) | rankSixTupleOutside code v q.1 = true} := by
    ext q
    exact and_congr_right fun _ => (hO code q.1).symm
  rw [hIn,hOut,hOut,set_filter_card,set_filter_card,set_filter_card] at hQ
  exact hQ

/-- The normalized support occurs in a region generated by two or
three explicit vectors. This interface suffices for complete
enumeration of the remaining finite cases. -/
theorem rankSix_census_tuple_region (code : Nat) (hDet : (rankSixCensusMatrix code).det ≠ 0)
    (E : Finset SixFibreLabel) (hE : E.card = 6) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions)
    (hNo : ¬ RankSixHasFivePairs (rankSixCensusPair code) (insert (0,1) (rankSixCoreOmissions ∪ E))) :
    (∃ v : Fin 2 → SixVector, RankSixTupleRegion code v E) ∨
    (∃ v : Fin 3 → SixVector, RankSixTupleRegion code v E) := by
  obtain ⟨W,hIso,hRegion⟩ := rankSix_census_tutte_region code hDet E hE h0 hDisjoint hNo
  dsimp only at hRegion
  rcases hRegion with ⟨hDim,hRange⟩ | ⟨hDim,hExtra,hRange⟩
  · obtain ⟨v,hc,hv,hr⟩ := tuple_region_of_basis code E W hIso hDim
      (fun inside outside outsideExtra => (outside ≤ 2 ∧ inside ≥ 5 ∧ outsideExtra = 0) ∨
        (outside ≤ 3 ∧ inside ≥ 6 ∧ outsideExtra ≤ 1)) hRange
    exact Or.inl ⟨v,hc,hv,Or.inl ⟨rfl,hr⟩⟩
  · obtain ⟨v,hc,hv,hr⟩ := tuple_region_of_basis code E W hIso hDim
      (fun inside outside outsideExtra => outsideExtra ≤ 1 ∧
        ((outside ≤ 3 ∧ inside ≥ 9) ∨ (outside ≤ 4 ∧ inside ≥ 8))) ⟨hExtra,hRange⟩
    exact Or.inr ⟨v,hc,hv,Or.inr ⟨rfl,hr⟩⟩

end PauliTomography

#print axioms PauliTomography.rankSix_census_tuple_region
