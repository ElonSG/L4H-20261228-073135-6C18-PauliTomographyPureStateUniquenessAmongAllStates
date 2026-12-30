import RankSixTutteFiniteRegions
import Mathlib.LinearAlgebra.StdBasis

open Finset Matrix Module

namespace PauliTomography

/-- Coordinate support of a tuple, using the ordinary six-coordinate
ambient vector space. -/
def sixTupleSupport {k : Nat} (v : Fin k → SixVector) : Finset (Fin 6) :=
  univ.filter fun i => (List.finRange k).any fun j => decide (v j i ≠ 0)

private theorem mem_sixTupleSupport {k : Nat} (v : Fin k → SixVector) (i : Fin 6) :
    i ∈ sixTupleSupport v ↔ ∃ j, v j i ≠ 0 := by
  simp [sixTupleSupport,List.any_eq_true]

private theorem rankSixCensusPair_unit (code : Nat) (x : SixVector) (i : Fin 6) :
    rankSixCensusPair code x (sixUnit i) = (rankSixCensusMatrix code *ᵥ x) i := by
  rw [← rankSixCensusBilin_apply,rankSixCensusBilin,Matrix.toBilin'_apply']
  rw [Matrix.dotProduct_mulVec, sixUnit,dotProduct_single_one]
  rw [Matrix.vecMul,Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro j _
  have h : rankSixCensusMatrix code j i = rankSixCensusMatrix code i j := by
    simp only [rankSixCensusMatrix,min_comm,max_comm,eq_comm (b := j)]
  change x j * rankSixCensusMatrix code j i = rankSixCensusMatrix code i j * x j
  rw [h,mul_comm]

/-- The support of the dual tuple is small because each nonzero
coordinate marks a core label outside the orthogonal complement. -/
theorem rankSixTutteDualSupport_bound {k : Nat} (code : Nat) (v : Fin k → SixVector)
    (E : Finset SixFibreLabel) (hRegion : RankSixTupleRegion code v E) :
    (sixTupleSupport (fun i => rankSixCensusMatrix code *ᵥ v i)).card ≤ k+1 := by
  rcases hRegion with ⟨_,_,hCounts⟩
  have he : (sixTupleSupport (fun i => rankSixCensusMatrix code *ᵥ v i)).card =
      (rankSixCoreOmissions.filter (fun q => rankSixTupleOutside code v q.1 = true)).card := by
    have hinj : Function.Injective (fun i : Fin 6 => (sixUnit i, (0 : ZMod 2))) :=
      fun _ _ h => unit_injective (congrArg Prod.fst h)
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext q
    simp only [rankSixCoreOmissions, mem_filter, mem_image, mem_univ,true_and,mem_sixTupleSupport]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j,hj⟩ := hi
      refine ⟨⟨i,rfl⟩,List.any_eq_true.mpr ⟨j,by simp,?_⟩⟩
      rw [decide_eq_true_eq,rankSixCensusPair_unit]
      exact hj
    · rintro ⟨⟨i,rfl⟩,hi⟩
      obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
      rw [decide_eq_true_eq,rankSixCensusPair_unit] at hj
      exact ⟨i,⟨j,hj⟩,rfl⟩
  have hle : (rankSixCoreOmissions.filter fun q => rankSixTupleOutside code v q.1 = true).card ≤
      ((rankSixCoreOmissions ∪ E).filter fun q => rankSixTupleOutside code v q.1 = true).card :=
    card_le_card (filter_subset_filter _ subset_union_left)
  rw [he]
  dsimp only [rankSixTutteCounts] at hCounts
  rcases hCounts with ⟨h,⟨ho,_,_⟩ | ⟨ho,_,_⟩⟩ | ⟨h,_,⟨ho,_⟩ | ⟨ho,_⟩⟩ <;> omega

private theorem tupleSpace_subset_coordinates {k : Nat} (v : Fin k → SixVector)
    (x : SixVector) (hx : x ∈ rankSixTupleSpace v) :
    ∀ i ∉ sixTupleSupport v, x i = 0 := by
  obtain ⟨c,_,rfl⟩ := mem_image.mp hx
  intro i hi
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : v j i = 0 := by
    by_contra h
    exact hi ((mem_sixTupleSupport v i).mpr ⟨j,h⟩)
  simp [Pi.smul_apply,h]

/-- A tuple with these labels has image in exactly those tuples
supported by its active coordinate mask. -/
theorem rankSixTutteDualSpace_subset_coordinates {k : Nat} (code : Nat)
    (v : Fin k → SixVector) (x : SixVector)
    (hx : x ∈ rankSixTupleSpace (fun i => rankSixCensusMatrix code *ᵥ v i)) :
    ∀ i ∉ sixTupleSupport (fun i => rankSixCensusMatrix code *ᵥ v i), x i = 0 :=
  tupleSpace_subset_coordinates _ _ hx


private def sixDotBilin : LinearMap.BilinForm (ZMod 2) SixVector :=
  (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).toBilin'

private theorem sixDotBilin_apply (x y : SixVector) : sixDotBilin x y = sixDot x y := by
  rw [sixDotBilin, Matrix.toBilin'_apply', Matrix.one_mulVec]
  rfl

private theorem sixDotBilin_nondegenerate : sixDotBilin.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

private theorem sixDot_unit (x : SixVector) (i : Fin 6) : sixDot x (sixUnit i) = x i := by
  exact dotProduct_single_one x i

set_option maxHeartbeats 1000000 in
/-- A subspace whose active coordinates exceed its dimension by at
most one is a coordinate space or a single coordinate hyperplane. -/
theorem rankSix_coordinate_hyperplane (W : Submodule (ZMod 2) SixVector)
    (I : Finset (Fin 6))
    (hSupp : ∀ x ∈ W, ∀ i ∉ I, x i = 0)
    (hSize : I.card ≤ finrank (ZMod 2) W + 1) :
    ∃ n : SixVector, (∀ i ∉ I, n i = 0) ∧
      ((I.card = finrank (ZMod 2) W ∧ n = 0) ∨
        (I.card = finrank (ZMod 2) W + 1 ∧ n ≠ 0)) ∧
      ∀ x : SixVector, x ∈ W ↔ (∀ i ∉ I, x i = 0) ∧ sixDot n x = 0 := by
  classical
  let A := Pi.spanSubset (ZMod 2) (I : Set (Fin 6))
  have hWA : W ≤ A := fun x hx => Pi.mem_spanSubset_iff.mpr (hSupp x hx)
  have hRankA : finrank (ZMod 2) A = I.card := by
    rw [Pi.dim_spanSubset,Set.ncard_coe_finset]
  have hle : finrank (ZMod 2) W ≤ I.card := hRankA ▸ Submodule.finrank_mono hWA
  by_cases hSame : I.card = finrank (ZMod 2) W
  · have hEq : W = A := Submodule.eq_of_le_of_finrank_le hWA (hRankA.trans hSame).le
    exact ⟨0,by simp,Or.inl ⟨hSame,rfl⟩,fun x => by rw [hEq]; simp [A,Pi.mem_spanSubset_iff,sixDot]⟩
  have hDiff : I.card = finrank (ZMod 2) W + 1 := by omega
  let V := sixDotBilin.orthogonal W
  have hFin : finrank (ZMod 2) SixVector = 6 := by simp [SixVector]
  have hRankV : finrank (ZMod 2) V = 6 - finrank (ZMod 2) W := by
    rw [sixDotBilin.finrank_orthogonal sixDotBilin_nondegenerate W,hFin]
  have hSup : finrank (ZMod 2) (A ⊔ V : Submodule _ SixVector) ≤ 6 :=
    by simpa only [hFin] using (Submodule.finrank_le (A ⊔ V))
  have hWFin : finrank (ZMod 2) W ≤ 6 := by
    simpa only [hFin] using (Submodule.finrank_le W)
  have hSum : finrank (ZMod 2) (A ⊔ V : Submodule _ SixVector) +
      finrank (ZMod 2) (A ⊓ V : Submodule _ SixVector) =
      finrank (ZMod 2) A + finrank (ZMod 2) V :=
    Submodule.finrank_sup_add_finrank_inf_eq A V
  rw [hRankA,hRankV] at hSum
  have hInter : 0 < finrank (ZMod 2) (A ⊓ V : Submodule _ SixVector) := by omega
  obtain ⟨a,ha⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp hInter
  let n : SixVector := a.val
  have hn : n ≠ 0 := fun h => ha (Subtype.ext h)
  have hN : n ∈ A := a.property.1
  have hV : n ∈ V := a.property.2
  let H := A ⊓ LinearMap.ker (sixDotBilin n)
  have hWH : W ≤ H := by
    intro x hx
    refine ⟨hWA hx,?_⟩
    change sixDotBilin n x = 0
    have he : sixDotBilin x n = 0 := hV x hx
    rw [sixDotBilin_apply,show sixDot n x = sixDot x n from dotProduct_comm n x,← sixDotBilin_apply]
    exact he
  have hHA : H < A := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hi : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i,hi⟩ := hi
    have hMem : i ∈ I := by
      by_contra h
      exact hi (Pi.mem_spanSubset_iff.mp hN i h)
    have hu : sixUnit i ∈ A := by
      apply Pi.mem_spanSubset_iff.mpr
      intro j hj
      have hne : j ≠ i := fun h => hj (h.symm ▸ hMem)
      simp [sixUnit,hne]
    rw [← he] at hu
    have hz : sixDotBilin n (sixUnit i) = 0 := hu.2
    rw [sixDotBilin_apply,sixDot_unit] at hz
    exact hi hz
  have hH : finrank (ZMod 2) H ≤ finrank (ZMod 2) W := by
    have h := Submodule.finrank_lt_finrank_of_lt hHA
    rw [hRankA,hDiff] at h
    omega
  have hEq : W = H := Submodule.eq_of_le_of_finrank_le hWH hH
  refine ⟨n,Pi.mem_spanSubset_iff.mp hN,Or.inr ⟨hDiff,hn⟩,?_⟩
  intro x
  rw [hEq]
  change (x ∈ A ∧ sixDotBilin n x = 0) ↔ _
  rw [sixDotBilin_apply,Pi.mem_spanSubset_iff]
  rfl


private theorem tupleSpace_eq_span {k : Nat} (v : Fin k → SixVector) (x : SixVector) :
    x ∈ rankSixTupleSpace v ↔ x ∈ Submodule.span (ZMod 2) (Set.range v) := by
  rw [Submodule.mem_span_range_iff_exists_fun (ZMod 2)]
  simp [rankSixTupleSpace]

private theorem tupleSpace_dimension {k : Nat} (v : Fin k → SixVector)
    (hC : (rankSixTupleSpace v).card = 2 ^ k) :
    LinearIndependent (ZMod 2) v := by
  have hu : (univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have h := Finset.card_image_iff.mp (hC.trans hu.symm)
  exact linearIndependent_iff_injective_fintypeLinearCombination.mpr
    (fun _ _ he => h (mem_univ _) (mem_univ _) he)

private theorem tupleSpace_mulVec {k : Nat} (A : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hDet : A.det ≠ 0) (v : Fin k → SixVector) (x : SixVector) :
    A *ᵥ x ∈ rankSixTupleSpace (fun i => A *ᵥ v i) ↔ x ∈ rankSixTupleSpace v := by
  simp only [rankSixTupleSpace,mem_image,mem_univ,true_and]
  have h (c : Fin k → ZMod 2) : ∑ i, c i • (A *ᵥ v i) = A *ᵥ (∑ i, c i • v i) := by
    change (∑ i, c i • A.mulVecLin (v i)) = A.mulVecLin (∑ i, c i • v i)
    simp only [map_sum,map_smul]
  simp_rw [h]
  exact ⟨fun ⟨c,hc⟩ => ⟨c,Matrix.mulVec_injective_of_det_ne_zero hDet hc⟩,
    fun ⟨c,hc⟩ => ⟨c,congrArg (A *ᵥ ·) hc⟩⟩

/-- Every eligible tuple is represented by a small dual coordinate
support and either zero or one annihilating normal. -/
theorem rankSixTutteDualShape {k : Nat} (code : Nat)
    (hDet : (rankSixCensusMatrix code).det ≠ 0) (v : Fin k → SixVector)
    (E : Finset SixFibreLabel) (hRegion : RankSixTupleRegion code v E) :
    ∃ I : Finset (Fin 6), ∃ n : SixVector,
      (∀ i ∉ I, n i = 0) ∧ ((I.card = k ∧ n = 0) ∨ (I.card = k+1 ∧ n ≠ 0)) ∧
      (∀ i ∈ I, ∃ x ∈ rankSixTupleSpace v, (rankSixCensusMatrix code *ᵥ x) i ≠ 0) ∧
      ∀ x : SixVector, x ∈ rankSixTupleSpace v ↔
        (∀ i ∉ I, ((rankSixCensusMatrix code) *ᵥ x) i = 0) ∧
          sixDot n (rankSixCensusMatrix code *ᵥ x) = 0 := by
  let A := rankSixCensusMatrix code
  let w (i : Fin k) := A *ᵥ v i
  let W := Submodule.span (ZMod 2) (Set.range w)
  let I := sixTupleSupport w
  have hInd : LinearIndependent (ZMod 2) w :=
    (tupleSpace_dimension v hRegion.1).map' A.mulVecLin
      (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero hDet))
  have hW : finrank (ZMod 2) W = k := by
    rw [finrank_span_eq_card hInd,Fintype.card_fin]
  have hSupp : ∀ y ∈ W, ∀ i ∉ I, y i = 0 := by
    intro y hy
    exact tupleSpace_subset_coordinates w y ((tupleSpace_eq_span w y).mpr hy)
  have hSize : I.card ≤ finrank (ZMod 2) W + 1 := by
    rw [hW]
    exact rankSixTutteDualSupport_bound code v E hRegion
  obtain ⟨n,hn,hType,hDesc⟩ := rankSix_coordinate_hyperplane W I hSupp hSize
  refine ⟨I,n,hn,by simpa only [hW] using hType,?_,fun x => ?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := (mem_sixTupleSupport w i).mp hi
    exact ⟨v j,mem_image.mpr ⟨Pi.single j 1,mem_univ _,by simp [Pi.single_apply]⟩,hj⟩
  · exact ((tupleSpace_mulVec A hDet v x).symm.trans (tupleSpace_eq_span w _)).trans (hDesc _)


/-- The values on the chosen coordinates, extended by zero. -/
def sixRestrictCoordinates (I : Finset (Fin 6)) (x : SixVector) : SixVector :=
  fun i => if i ∈ I then x i else 0

private theorem sixPair_census_dual (code : Nat) (x y : SixVector) :
    rankSixCensusPair code x y = sixDot (rankSixCensusMatrix code *ᵥ x) y := by
  rw [← rankSixCensusBilin_apply,rankSixCensusBilin,Matrix.toBilin'_apply']
  rw [Matrix.dotProduct_mulVec]
  rw [show x ᵥ* rankSixCensusMatrix code = rankSixCensusMatrix code *ᵥ x from by
    funext i
    rw [← rankSixCensusPair_unit]
    rw [← rankSixCensusBilin_apply,rankSixCensusBilin,Matrix.toBilin'_apply',
      Matrix.dotProduct_mulVec,sixUnit,dotProduct_single_one]]
  rfl

private theorem sixDot_char2 (a b : ZMod 2) : a + b = 0 ↔ a = b :=
  (show ∀ a b : ZMod 2, a + b = 0 ↔ a = b by decide) a b

private theorem sixDot_values (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a

private theorem sixDotCoordinate_orthogonal (I : Finset (Fin 6)) (n x : SixVector)
    (hN : ∀ i ∉ I, n i = 0) :
    (∀ y : SixVector, (∀ i ∉ I, y i = 0) → sixDot n y = 0 → sixDot y x = 0) ↔
      sixRestrictCoordinates I x = 0 ∨ sixRestrictCoordinates I x = n := by
  classical
  have hu (i : Fin 6) (hi : i ∈ I) : ∀ l ∉ I, sixUnit i l = 0 := by
    intro l hl
    have hne : l ≠ i := fun h => hl (h.symm ▸ hi)
    simp [sixUnit,hne]
  have hDotRestrict (y : SixVector) (hy : ∀ i ∉ I, y i = 0) :
      sixDot y x = sixDot y (sixRestrictCoordinates I x) := by
    unfold sixDot
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ I
    · simp [sixRestrictCoordinates,h]
    · simp [sixRestrictCoordinates,h,hy i h]
  constructor
  · intro h
    by_cases hz : n = 0
    · left
      funext i
      by_cases hi : i ∈ I
      · have hs := h (sixUnit i) (hu i hi) (by simp [hz,sixDot])
        have hx : x i = 0 := by
          rwa [show sixDot (sixUnit i) x = sixDot x (sixUnit i) from dotProduct_comm _ _,
            sixDot_unit] at hs
        simp [sixRestrictCoordinates,hi,hx]
      · simp [sixRestrictCoordinates,hi]
    · have hSome : ∃ j, n j = 1 := by
        by_contra! h
        exact hz (funext fun i => (sixDot_values (n i)).resolve_right (h i))
      obtain ⟨j,hj⟩ := hSome
      have hJ : j ∈ I := by
        by_contra h
        have := hN j h
        rw [hj] at this
        exact one_ne_zero this
      have hEq : sixRestrictCoordinates I x = x j • n := by
        funext i
        by_cases hi : i ∈ I
        · let y : SixVector := sixUnit i + n i • sixUnit j
          have hy : ∀ l ∉ I, y l = 0 := by
            intro l hl
            simp [y,Pi.add_apply,Pi.smul_apply,hu i hi l hl,hu j hJ l hl]
          have hAll (z : SixVector) : sixDot z y = z i + n i * z j := by
            rw [← sixDotBilin_apply]
            simp only [y,map_add,map_smul,sixDotBilin_apply,sixDot_unit,smul_eq_mul]
          have hyN : sixDot n y = 0 := by
            rw [hAll,hj,mul_one,sixDot_char2]
          have hX := h y hy hyN
          rw [show sixDot y x = sixDot x y from dotProduct_comm _ _,hAll,sixDot_char2] at hX
          simpa [sixRestrictCoordinates,hi,Pi.smul_apply,smul_eq_mul,mul_comm] using hX
        · simp [sixRestrictCoordinates,hi,Pi.smul_apply,hN i hi]
      rcases sixDot_values (x j) with hZ | hOne
      · exact Or.inl (by simpa [hZ] using hEq)
      · exact Or.inr (by simpa [hOne] using hEq)
  · rintro (h | h) y hy hny
    · rw [hDotRestrict y hy,h]
      simp [sixDot]
    · rw [hDotRestrict y hy,h,show sixDot y n = sixDot n y from dotProduct_comm _ _]
      exact hny

private theorem sixTupleOutside_false_spec {k : Nat} (code : Nat)
    (v : Fin k → SixVector) (x : SixVector) :
    rankSixTupleOutside code v x = false ↔
      ∀ y ∈ rankSixTupleSpace v, rankSixCensusPair code y x = 0 := by
  rw [rankSixTupleOutside,List.any_eq_false]
  simp only [List.mem_finRange,true_implies,decide_eq_true_eq,not_ne_iff]
  constructor
  · intro h y hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    rw [← rankSixCensusBilin_apply,LinearMap.BilinForm.sum_left]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.BilinForm.smul_left,rankSixCensusBilin_apply,h,mul_zero]
  · intro h i
    exact h _ (mem_image.mpr ⟨Pi.single i 1,mem_univ _,by simp [Pi.single_apply]⟩)

/-- The small coordinate shape also decides the original
orthogonality condition without reconstructing any preimages. -/
theorem rankSixTutteDualShape_orthogonal {k : Nat} (code : Nat)
    (hDet : (rankSixCensusMatrix code).det ≠ 0) (v : Fin k → SixVector)
    (I : Finset (Fin 6)) (n : SixVector) (hN : ∀ i ∉ I, n i = 0)
    (hShape : ∀ y : SixVector, y ∈ rankSixTupleSpace v ↔
      (∀ i ∉ I, ((rankSixCensusMatrix code) *ᵥ y) i = 0) ∧
        sixDot n (rankSixCensusMatrix code *ᵥ y) = 0)
    (x : SixVector) :
    rankSixTupleOutside code v x = false ↔
      sixRestrictCoordinates I x = 0 ∨ sixRestrictCoordinates I x = n := by
  rw [sixTupleOutside_false_spec,← sixDotCoordinate_orthogonal I n x hN]
  let A := rankSixCensusMatrix code
  have hSurj := Finite.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero hDet)
  constructor
  · intro h y hy hDot
    obtain ⟨z,rfl⟩ := hSurj y
    exact (sixPair_census_dual code z x) ▸ h z ((hShape z).mpr ⟨hy,hDot⟩)
  · intro h y hy
    obtain ⟨hSupp,hDot⟩ := (hShape y).mp hy
    rw [sixPair_census_dual]
    exact h _ hSupp hDot

end PauliTomography

#print axioms PauliTomography.rankSixTutteDualShape
#print axioms PauliTomography.rankSixTutteDualShape_orthogonal
