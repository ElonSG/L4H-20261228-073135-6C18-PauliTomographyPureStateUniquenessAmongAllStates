import RankSixTutteTraversal
import RankSixTutteDualSupport
import RankSixRepresentativeNonsingular
import RankSixPackedRepresentatives
import RankSixPackedDot
import RankSixCensusCompleteness

open Finset Matrix

namespace PauliTomography

def sixMaskSupport (m : Fin 64) : Finset (Fin 6) :=
  Finset.univ.filter fun j => m.val.testBit j.val = true

set_option maxRecDepth 10000 in
private theorem rankSixBitVector_surjective :
    ∀ x : SixVector, ∃ n : Fin 64, rankSixBitVector n.val = x := by
  decide +kernel

private theorem sixMaskSupport_surjective (I : Finset (Fin 6)) :
    ∃ m, sixMaskSupport m = I := by
  let x (i : Fin 6) : ZMod 2 := if i ∈ I then 1 else 0
  obtain ⟨m,hm⟩ := rankSixBitVector_surjective x
  refine ⟨m,?_⟩
  ext i
  have hh := congrFun hm i
  change (if m.val.testBit i.val then (1 : ZMod 2) else 0) =
    (if i ∈ I then 1 else 0) at hh
  simp only [sixMaskSupport,mem_filter,mem_univ,true_and]
  cases h : m.val.testBit i.val <;> by_cases hi : i ∈ I <;> simp_all

private theorem rankSixBitVector_label (q : Fin 128) :
    rankSixBitVector (q.val / 2) = (decodeSixCensusLabel q).1 := by
  funext i
  change (if (q.val/2).testBit i.val then 1 else 0) =
    if q.val.testBit (i.val+1) then 1 else 0
  rw [Nat.testBit_div_two]

private theorem rankSixBitVector_zero : rankSixBitVector 0 = 0 := by decide

def rankSixTutteShapes (k : Nat) : List (Fin 64 × Fin 64) :=
  (List.finRange 64).flatMap fun m =>
    let count := (sixMaskSupport m).card
    if count = k then [(m,0)]
    else if count = k+1 then
      (List.finRange 64).filterMap fun n =>
        if n.val ≠ 0 ∧ (sixMaskSupport n).card ≠ 1 ∧ n.val &&& m.val = n.val
        then some (m,n) else none
    else []

private theorem rankSixTutteShapes_mem (k : Nat) (m n : Fin 64)
    (hSupp : n.val &&& m.val = n.val)
    (hK : ((sixMaskSupport m).card = k ∧ n.val = 0) ∨
      ((sixMaskSupport m).card = k+1 ∧ n.val ≠ 0 ∧ (sixMaskSupport n).card ≠ 1)) :
    (m,n) ∈ rankSixTutteShapes k := by
  refine List.mem_flatMap.mpr ⟨m,by simp,?_⟩
  rcases hK with ⟨hk,hn⟩ | ⟨hk,hn,hOne⟩
  · have h : n = 0 := Fin.ext hn
    simp [hk,h]
  · have hnFin : n ≠ 0 := fun h => hn (congrArg Fin.val h)
    simp [hk,List.mem_filterMap,hnFin,hSupp,hOne]

def rankSixTutteShapeInside
    (r : Fin rankSixCensusGraphRepresentatives.size) (m n : Fin 64) (q : Fin 128) : Bool :=
  let y := rankSixApplyPackedRepresentative r (q.val / 2)
  (y &&& m.val == y) && !rankSixPackedDot n.val y

def rankSixTutteShapeOutside (m n : Fin 64) (q : Fin 128) : Bool :=
  let y := (q.val/2) &&& m.val
  (y != 0) && (y != n.val)

theorem rankSixTutteShapeInside_spec
    (r : Fin rankSixCensusGraphRepresentatives.size) (m n : Fin 64) (q : Fin 128) :
    rankSixTutteShapeInside r m n q = true ↔
      let y := rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] *ᵥ (decodeSixCensusLabel q).1
      (∀ i ∉ sixMaskSupport m, y i = 0) ∧ sixDot (rankSixBitVector n.val) y = 0 := by
  let y := rankSixApplyPackedRepresentative r (q.val / 2)
  have hy : y < 64 := rankSixApplyPackedMatrix_lt _ _
  have hA : rankSixBitVector y =
      rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] *ᵥ (decodeSixCensusLabel q).1 := by
    rw [← rankSixBitVector_label q]
    exact rankSixApplyPackedRepresentative_correct r (q.val/2)
  have hP : rankSixPackedDot n.val y = false ↔ sixDot (rankSixBitVector n.val) (rankSixBitVector y) = 0 := by
    rw [← rankSixPackedDot_correct]
    cases rankSixPackedDot n.val y <;> decide
  change ((y &&& m.val == y) && !rankSixPackedDot n.val y) = true ↔ _
  rw [Bool.and_eq_true_iff,beq_iff_eq,Bool.not_eq_true',hP,rankSixPackedSupported_iff hy,hA]
  simp only [sixMaskSupport,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    refine ⟨fun i hi => ?_,h.2⟩
    by_contra hnz
    exact hi (h.1 i hnz)
  · intro h
    refine ⟨fun i hnz => ?_,h.2⟩
    by_contra hb
    exact hnz (h.1 i hb)

theorem rankSixTutteShapeOutside_spec (m n : Fin 64) (q : Fin 128) :
    rankSixTutteShapeOutside m n q = false ↔
      sixRestrictCoordinates (sixMaskSupport m) (decodeSixCensusLabel q).1 = 0 ∨
      sixRestrictCoordinates (sixMaskSupport m) (decodeSixCensusLabel q).1 = rankSixBitVector n.val := by
  let y := (q.val/2) &&& m.val
  have hY : y < 64 := by
    unfold y
    exact Nat.and_lt_two_pow (n := 6) (q.val / 2) m.isLt
  have he : rankSixBitVector y = sixRestrictCoordinates (sixMaskSupport m) (decodeSixCensusLabel q).1 := by
    funext i
    rw [← rankSixBitVector_label q]
    simp only [y,rankSixBitVector_and,sixRestrictCoordinates,sixMaskSupport,mem_filter,mem_univ,true_and]
  have hZero : y = 0 ↔ rankSixBitVector y = 0 := by
    rw [← rankSixBitVector_zero]
    exact ⟨congrArg _,rankSixBitVector_injective hY (by decide)⟩
  have hNormal : y = n.val ↔ rankSixBitVector y = rankSixBitVector n.val :=
    ⟨congrArg _,rankSixBitVector_injective hY n.isLt⟩
  change ((y != 0) && (y != n.val)) = false ↔ _
  rw [Bool.and_eq_false_iff]
  simp only [bne_eq_false_iff_eq,hZero,hNormal,he]

theorem rankSixTutteEligibleShape {k : Nat}
    (r : Fin rankSixCensusGraphRepresentatives.size) (v : Fin k → SixVector)
    (E : Finset SixFibreLabel) (hRegion : RankSixTupleRegion rankSixCensusGraphRepresentatives[r] v E) :
    ∃ t ∈ rankSixTutteShapes k,
      (∀ q, rankSixTutteShapeInside r t.1 t.2 q = decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v)) ∧
      (∀ q, rankSixTutteShapeOutside t.1 t.2 q =
        rankSixTupleOutside rankSixCensusGraphRepresentatives[r] v (decodeSixCensusLabel q).1) := by
  let code := rankSixCensusGraphRepresentatives[r]
  have hDet := rankSixCensusRepresentative_det_ne_zero r
  obtain ⟨I,n,hN,hType,hFull,hShape⟩ := rankSixTutteDualShape code hDet v E hRegion
  obtain ⟨m,hm⟩ := sixMaskSupport_surjective I
  obtain ⟨c,hc⟩ := rankSixBitVector_surjective n
  subst I
  subst n
  have hcSub : c.val &&& m.val = c.val := by
    rw [rankSixPackedSupported_iff c.isLt]
    intro i hi
    by_contra h
    exact hi (hN i (by simp [sixMaskSupport,h]))
  have hcNull : c.val = 0 ↔ rankSixBitVector c.val = 0 := by
    rw [← rankSixBitVector_zero]
    exact ⟨congrArg _,rankSixBitVector_injective c.isLt (by decide)⟩
  have hType' : ((sixMaskSupport m).card = k ∧ c.val = 0) ∨
      ((sixMaskSupport m).card = k+1 ∧ c.val ≠ 0 ∧ (sixMaskSupport c).card ≠ 1) := by
    rcases hType with ⟨hk,hz⟩ | ⟨hk,hz⟩
    · exact Or.inl ⟨hk,hcNull.mpr hz⟩
    · refine Or.inr ⟨hk,fun h => hz (hcNull.mp h),?_⟩
      intro hOne
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hOne
      have hb : c.val.testBit i.val = true := by
        have := Finset.mem_singleton_self (a := i)
        rw [← hi] at this
        simpa [sixMaskSupport] using this
      have hNi : rankSixBitVector c.val i = 1 := by change (if c.val.testBit _ then (1 : ZMod 2) else 0) = _; simp [hb]
      have him : i ∈ sixMaskSupport m := by
        by_contra h
        exact one_ne_zero (hNi.symm.trans (hN i h))
      obtain ⟨x,hx,hxi⟩ := hFull i him
      have hDot := (hShape x).mp hx |>.2
      unfold sixDot at hDot
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),hNi,one_mul] at hDot
      · exact hxi hDot
      · have hNzero : rankSixBitVector c.val j = 0 := by
          have hm : j ∉ sixMaskSupport c := by simpa [hi] using hj
          have hb : c.val.testBit j.val = false := by simpa [sixMaskSupport] using hm
          change (if c.val.testBit _ then (1 : ZMod 2) else 0) = _; simp [hb]
        rw [hNzero,zero_mul]
  refine ⟨(m,c),rankSixTutteShapes_mem k m c hcSub hType',?_,?_⟩
  · intro q
    apply Bool.eq_iff_iff.mpr
    rw [rankSixTutteShapeInside_spec,decide_eq_true_eq,hShape]
  · intro q
    have hs := rankSixTutteDualShape_orthogonal code hDet v _ _ hN hShape (decodeSixCensusLabel q).1
    have hp := rankSixTutteShapeOutside_spec m c q
    cases ho : rankSixTutteShapeOutside m c q <;>
      cases hv : rankSixTupleOutside code v (decodeSixCensusLabel q).1 <;> simp_all

/-- Check one dual coordinate shape. The cheap guard discards shapes
that are not isotropic under the original pairing. -/
def verifyRankSixTutteShape (leaf : List (Fin 128) → Bool) (k : Nat)
    (r : Fin rankSixCensusGraphRepresentatives.size) (m n : Fin 64) : Bool :=
  let inSpace := rankSixTutteShapeInside r m n
  let outside := rankSixTutteShapeOutside m n
  if (List.finRange 128).all (fun q => !(inSpace q && outside q)) then
    verifySixTuttePackedClassified leaf k inSpace outside
  else true

def verifyRankSixTutteGraph (leaf : List (Fin 128) → Bool) (k : Nat)
    (r : Fin rankSixCensusGraphRepresentatives.size) : Bool :=
  (rankSixTutteShapes k).all fun t => verifyRankSixTutteShape leaf k r t.1 t.2

/-- Every packed chart with a valid region appears in the shape check. -/
theorem verifyRankSixTutteGraph_complete {k : Nat} (leaf : List (Fin 128) → Bool)
    (r : Fin rankSixCensusGraphRepresentatives.size) (v : Fin k → SixVector)
    (E : Finset SixFibreLabel) (hE : E.card = 6) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions)
    (hRegion : RankSixTupleRegion rankSixCensusGraphRepresentatives[r] v E)
    (hCheck : verifyRankSixTutteGraph leaf k r = true) :
    ∃ labels : List (Fin 128), labels.Nodup ∧
      (labels.map decodeSixCensusLabel).toFinset = insert (0,1) (rankSixCoreOmissions ∪ E) ∧
      leaf labels = true := by
  obtain ⟨⟨m,n⟩,hm,hi,ho⟩ := rankSixTutteEligibleShape r v E hRegion
  have hGuard : (List.finRange 128).all (fun q =>
      !(rankSixTutteShapeInside r m n q && rankSixTutteShapeOutside m n q)) = true := by
    apply List.all_eq_true.mpr
    intro q _
    rw [hi,ho]
    by_cases h : (decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v
    · simp only [h, decide_true, Bool.true_and, Bool.not_eq_true']
      exact tupleRegion_iso _ v hRegion.2.1 _ h
    · simp [h]
  have ht := List.all_eq_true.mp hCheck _ hm
  simp only [verifyRankSixTutteShape,hGuard,ite_true] at ht
  rw [verifySixTuttePackedClassified_eq leaf _ v _ _ hi ho] at ht
  exact verifySixTuttePackedSupports_complete _ _ v E hE h0 hDisjoint hRegion ht

theorem rankSix_tutte_shape_coverage_of_checks
    (leaf : Nat → List (Fin 128) → Bool)
    (hLeaf : ∀ code labels, labels.Nodup → leaf code labels = true →
      RankSixLeafExclusion (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset ∨
      RankSixHasFivePairs (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset)
    (hCheck2 : ∀ r : Fin rankSixCensusGraphRepresentatives.size,
      verifyRankSixTutteGraph (leaf rankSixCensusGraphRepresentatives[r]) 2 r = true)
    (hCheck3 : ∀ r : Fin rankSixCensusGraphRepresentatives.size,
      verifyRankSixTutteGraph (leaf rankSixCensusGraphRepresentatives[r]) 3 r = true) :
    RankSixCensusLeafCoverage := by
  intro r E hE h0 hDisjoint
  dsimp only
  intro _ hNo
  let code := rankSixCensusGraphRepresentatives[r]
  have hApply {k : Nat} (v : Fin k → SixVector) (hRegion : RankSixTupleRegion code v E)
      (hCheck : verifyRankSixTutteGraph (leaf code) k r = true) :
      RankSixLeafExclusion (rankSixCensusPair code) (insert (0,1) (rankSixCoreOmissions ∪ E)) := by
    obtain ⟨labels,hN,hEq,hL⟩ := verifyRankSixTutteGraph_complete _ r v E hE h0 hDisjoint hRegion hCheck
    have h := hLeaf code labels hN hL
    rw [hEq] at h
    exact h.resolve_right hNo
  rcases rankSix_census_tuple_region code (rankSixCensusRepresentative_det_ne_zero r) E hE h0 hDisjoint hNo
    with ⟨v,hR⟩ | ⟨v,hR⟩
  · exact hApply v hR (hCheck2 r)
  · exact hApply v hR (hCheck3 r)


/-- Check every shape whose support mask lies in this half-open range. -/
def verifyRankSixTutteGraphRange (leaf : List (Fin 128) → Bool) (k : Nat)
    (r : Fin rankSixCensusGraphRepresentatives.size) (start stop : Nat) : Bool :=
  (rankSixTutteShapes k).all fun t =>
    if start ≤ t.1.val ∧ t.1.val < stop then
      verifyRankSixTutteShape leaf k r t.1 t.2
    else true

theorem verifyRankSixTutteGraph_of_ranges (leaf : List (Fin 128) → Bool) (k : Nat)
    (r : Fin rankSixCensusGraphRepresentatives.size) (width : Nat) (hWidth : 0 < width)
    (hCheck : ∀ i : Fin (64 / width + 1),
      verifyRankSixTutteGraphRange leaf k r (i.val * width) ((i.val+1) * width) = true) :
    verifyRankSixTutteGraph leaf k r = true := by
  apply List.all_eq_true.mpr
  rintro ⟨m,n⟩ hm
  let i : Fin (64 / width + 1) := ⟨m.val / width,
    Nat.lt_succ_of_le (Nat.div_le_div_right m.isLt.le)⟩
  have hi : i.val * width ≤ m.val := Nat.div_mul_le_self _ _
  have hj : m.val < (i.val+1) * width := (Nat.div_lt_iff_lt_mul hWidth).mp (Nat.lt_succ_self _)
  have h := List.all_eq_true.mp (hCheck i) (m,n) hm
  simpa only [Prod.fst,Prod.snd,hi,hj,true_and,ite_true] using h

theorem verifyRankSixTutteGraph_split (leaf : List (Fin 128) → Bool) (k : Nat)
    (r : Fin rankSixCensusGraphRepresentatives.size) (p : Nat)
    (hLeft : verifyRankSixTutteGraphRange leaf k r 0 p = true)
    (hRight : verifyRankSixTutteGraphRange leaf k r p 64 = true) :
    verifyRankSixTutteGraph leaf k r = true := by
  apply List.all_eq_true.mpr
  rintro ⟨m,n⟩ hm
  by_cases h : m.val < p
  · simpa only [Nat.zero_le,h,Prod.fst,Prod.snd,true_and,ite_true] using List.all_eq_true.mp hLeft _ hm
  · simpa only [not_lt.mp h,m.isLt,Prod.fst,Prod.snd,true_and,ite_true] using List.all_eq_true.mp hRight _ hm

end PauliTomography

#print axioms PauliTomography.rankSix_tutte_shape_coverage_of_checks
#print axioms PauliTomography.verifyRankSixTutteGraph_of_ranges
