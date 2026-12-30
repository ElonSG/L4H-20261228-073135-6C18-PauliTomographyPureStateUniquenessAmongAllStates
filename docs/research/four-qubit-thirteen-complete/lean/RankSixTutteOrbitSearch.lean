import RankSixTutteOrbitGeometry
import RankSixTutteOrbitCertificate
import RankSixCensusCompleteness

open Finset Matrix

namespace PauliTomography

private theorem rankSixBitVector_perm_bits (e : Equiv.Perm (Fin 6)) (a b : Fin 64)
    (h : ∀ i : Fin 6, b.val.testBit i.val = a.val.testBit (e i).val) :
    rankSixBitVector b.val = permuteSix e (rankSixBitVector a.val) := by
  funext i
  simp [rankSixBitVector,permuteSix,h]

private theorem rankSixShapeCover_perm {k : Nat}
    (r : Fin rankSixCensusGraphRepresentatives.size) (e : Equiv.Perm (Fin 6))
    (hEdge : ∀ i j, rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] i j =
      rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] (e i) (e j))
    (v : Fin k → SixVector) (m n m' n' : Fin 64)
    (hm : ∀ i : Fin 6, m'.val.testBit i.val = m.val.testBit (e i).val)
    (hn : ∀ i : Fin 6, n'.val.testBit i.val = n.val.testBit (e i).val)
    (hi : ∀ q, rankSixTutteShapeInside r m n q = decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v))
    (ho : ∀ q, rankSixTutteShapeOutside m n q =
      rankSixTupleOutside rankSixCensusGraphRepresentatives[r] v (decodeSixCensusLabel q).1) :
    (∀ q, rankSixTutteShapeInside r m' n' q =
      decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace (fun i => permuteSix e (v i)))) ∧
    (∀ q, rankSixTutteShapeOutside m' n' q =
      rankSixTupleOutside rankSixCensusGraphRepresentatives[r]
        (fun i => permuteSix e (v i)) (decodeSixCensusLabel q).1) := by
  let code := rankSixCensusGraphRepresentatives[r]
  let L := permuteSixLabels e
  have hSupport (i : Fin 6) : i ∈ sixMaskSupport m' ↔ e i ∈ sixMaskSupport m := by
    simp [sixMaskSupport,hm]
  have hN := rankSixBitVector_perm_bits e n n' hn
  have hImage (x : SixVector) :
      permuteSix e x ∈ rankSixTupleSpace (fun i => permuteSix e (v i)) ↔
        x ∈ rankSixTupleSpace v := by
    rw [rankSixPermute_tupleSpace e]
    exact mem_map' (permuteSix e).toEmbedding
  have hRestrict (x : SixVector) :
      sixRestrictCoordinates (sixMaskSupport m') (permuteSix e x) =
        permuteSix e (sixRestrictCoordinates (sixMaskSupport m) x) := by
    funext i
    simp [sixRestrictCoordinates,permuteSix,hSupport]
  constructor
  · intro q
    let z := sixCensusLabelEquiv.symm (L.symm (decodeSixCensusLabel q))
    have hq : (decodeSixCensusLabel q).1 = permuteSix e (decodeSixCensusLabel z).1 := by
      have hz : decodeSixCensusLabel z = L.symm (decodeSixCensusLabel q) :=
        sixCensusLabelEquiv.apply_symm_apply _
      exact congrArg Prod.fst ((L.apply_symm_apply (decodeSixCensusLabel q)).symm.trans
        (congrArg L hz.symm))
    have hZero (x : SixVector) :
        (∀ i ∉ sixMaskSupport m', (permuteSix e x) i = 0) ↔ (∀ i ∉ sixMaskSupport m, x i = 0) := by
      refine ⟨fun h i hi => ?_,fun h i hi => h (e i) (fun he => hi ((hSupport i).mpr he))⟩
      have ht := h (e.symm i) (fun hm => hi (by simpa using (hSupport (e.symm i)).mp hm))
      simpa [permuteSix] using ht
    have hs := (rankSixTutteShapeInside_spec r m n z).symm
    have hp := rankSixTutteShapeInside_spec r m' n' q
    change (rankSixTutteShapeInside r m' n' q = true ↔
      (∀ i ∉ sixMaskSupport m', (rankSixCensusMatrix code *ᵥ (decodeSixCensusLabel q).1) i = 0) ∧
      sixDot (rankSixBitVector n'.val) (rankSixCensusMatrix code *ᵥ (decodeSixCensusLabel q).1) = 0) at hp
    apply Bool.eq_iff_iff.mpr
    rw [hp,hq,rankSixPermute_matrix_action code e hEdge,hN,rankSixPermute_sixDot,hZero,
      hs,hi,decide_eq_true_eq,decide_eq_true_eq,hImage]
  · intro q
    let z := sixCensusLabelEquiv.symm (L.symm (decodeSixCensusLabel q))
    have hq : (decodeSixCensusLabel q).1 = permuteSix e (decodeSixCensusLabel z).1 := by
      have hz : decodeSixCensusLabel z = L.symm (decodeSixCensusLabel q) :=
        sixCensusLabelEquiv.apply_symm_apply _
      exact congrArg Prod.fst ((L.apply_symm_apply (decodeSixCensusLabel q)).symm.trans
        (congrArg L hz.symm))
    have hh := rankSixTutteShapeOutside_spec m n z
    have hg : rankSixTutteShapeOutside m' n' q = false ↔ rankSixTutteShapeOutside m n z = false := by
      rw [rankSixTutteShapeOutside_spec,hh,hq,hRestrict,hN]
      have hZero (x : SixVector) : permuteSix e x = 0 ↔ x = 0 := by
        exact ⟨fun h => (permuteSix e).injective (h.trans (permuteSix_zero e).symm),
          fun h => h ▸ permuteSix_zero e⟩
      simp only [hZero,(permuteSix e).injective.eq_iff]
    have he : rankSixTutteShapeOutside m' n' q = rankSixTutteShapeOutside m n z := by
      cases h1 : rankSixTutteShapeOutside m' n' q <;> cases h2 : rankSixTutteShapeOutside m n z <;> simp_all
    rw [he,ho,hq,rankSixPermute_tupleOutside code e hEdge]

/-- Check a shape only when it has no verified automorphism descent.
The accumulator is generic so a leaf can use partial packed statistics. -/
def verifyRankSixTutteOrbitShapeAcc {β : Type}
    (add : Fin 128 → β → β) (leaf : β → Bool) (seed : β)
    (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size) (m n : Fin 64) : Bool :=
  if (verifyRankSixTutteOrbitDescent k r m n).isSome then true
  else
    let inside := rankSixTutteShapeInside r m n
    let outside := rankSixTutteShapeOutside m n
    if (List.finRange 128).all (fun q => !(inside q && outside q)) then
      verifySixTutteClassifiedAcc add leaf seed k inside outside
    else true

/-- Check one disjoint range of dual masks. -/
def verifyRankSixTutteOrbitGraphRangeAcc {β : Type}
    (add : Fin 128 → β → β) (leaf : β → Bool) (seed : β)
    (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size) (start stop : Nat) : Bool :=
  (rankSixTutteShapes k).all fun t =>
    if start ≤ t.1.val ∧ t.1.val < stop then
      verifyRankSixTutteOrbitShapeAcc add leaf seed k r t.1 t.2
    else true

theorem verifyRankSixTutteOrbitShape_of_checks {β : Type}
    (add : Fin 128 → β → β) (leaf : β → Bool) (seed : β) (k : Nat)
    (r : Fin rankSixCensusGraphRepresentatives.size)
    (blocks : List (Nat × Nat))
    (hcover : ∀ m : Fin 64, ∃ b ∈ blocks, b.1 ≤ m.val ∧ m.val < b.2)
    (hCheck : blocks.all (fun b => verifyRankSixTutteOrbitGraphRangeAcc add leaf seed k r b.1 b.2) = true)
    (m n : Fin 64) (hShape : (m,n) ∈ rankSixTutteShapes k) :
    verifyRankSixTutteOrbitShapeAcc add leaf seed k r m n = true := by
  obtain ⟨b,hB,hL,hR⟩ := hcover m
  have h := List.all_eq_true.mp hCheck b hB
  have h := List.all_eq_true.mp h (m,n) hShape
  simpa only [Prod.fst,Prod.snd,hL,hR,true_and,ite_true] using h

private theorem rankSixTutteOrbitLeaf_of_shape {β : Type} {k : Nat}
    (r : Fin rankSixCensusGraphRepresentatives.size)
    (add : Fin 128 → β → β) (project : List (Fin 128) → β)
    (hAdd : ∀ q xs, project (q::xs) = add q (project xs))
    (leaf : β → Bool)
    (hLeaf : ∀ labels, labels.Nodup → leaf (project labels) = true →
      RankSixLeafExclusion (rankSixCensusPair rankSixCensusGraphRepresentatives[r])
        (labels.map decodeSixCensusLabel).toFinset ∨
      RankSixHasFivePairs (rankSixCensusPair rankSixCensusGraphRepresentatives[r])
        (labels.map decodeSixCensusLabel).toFinset)
    (hCheck : ∀ m n : Fin 64, (m,n) ∈ rankSixTutteShapes k →
      verifyRankSixTutteOrbitShapeAcc add leaf (project (1::sixTuttePackedCore)) k r m n = true) :
    ∀ (m n : Fin 64) (v : Fin k → SixVector) (E : Finset SixFibreLabel),
      E.card = 6 → (∀ q ∈ E, q.1 ≠ 0) → Disjoint E rankSixCoreOmissions →
      RankSixTupleRegion rankSixCensusGraphRepresentatives[r] v E →
      (m,n) ∈ rankSixTutteShapes k →
      (∀ q, rankSixTutteShapeInside r m n q = decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v)) →
      (∀ q, rankSixTutteShapeOutside m n q =
        rankSixTupleOutside rankSixCensusGraphRepresentatives[r] v (decodeSixCensusLabel q).1) →
      ¬ RankSixHasFivePairs (rankSixCensusPair rankSixCensusGraphRepresentatives[r])
        (insert (0,1) (rankSixCoreOmissions ∪ E)) →
      RankSixLeafExclusion (rankSixCensusPair rankSixCensusGraphRepresentatives[r])
        (insert (0,1) (rankSixCoreOmissions ∪ E)) := by
  let code := rankSixCensusGraphRepresentatives[r]
  let P := rankSixCensusPair code
  have keyInduction : ∀ w : Nat, ∀ (m n : Fin 64) (v : Fin k → SixVector) (E : Finset SixFibreLabel),
      64*m.val + n.val = w →
      E.card = 6 → (∀ q ∈ E, q.1 ≠ 0) → Disjoint E rankSixCoreOmissions →
      RankSixTupleRegion code v E → (m,n) ∈ rankSixTutteShapes k →
      (∀ q, rankSixTutteShapeInside r m n q = decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v)) →
      (∀ q, rankSixTutteShapeOutside m n q = rankSixTupleOutside code v (decodeSixCensusLabel q).1) →
      ¬ RankSixHasFivePairs P (insert (0,1) (rankSixCoreOmissions ∪ E)) →
      RankSixLeafExclusion P (insert (0,1) (rankSixCoreOmissions ∪ E)) := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro m n v E hKey hE h0 hDisjoint hRegion hShape hi ho hNo
      cases hd : verifyRankSixTutteOrbitDescent k r m n with
      | none =>
        have hGuard : (List.finRange 128).all (fun q =>
            !(rankSixTutteShapeInside r m n q && rankSixTutteShapeOutside m n q)) = true := by
          apply List.all_eq_true.mpr
          intro q _
          rw [hi,ho]
          by_cases h : (decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v
          · simp only [h,decide_true,Bool.true_and,Bool.not_eq_true']
            exact tupleRegion_iso code v hRegion.2.1 _ h
          · simp [h]
        have h := hCheck m n hShape
        simp only [verifyRankSixTutteOrbitShapeAcc,hd,Option.isSome_none,Bool.false_eq_true,
          ite_false,hGuard,ite_true] at h
        rw [verifySixTutteClassifiedAcc_eq add project hAdd,
          verifySixTuttePackedClassified_eq _ code v _ _ hi ho] at h
        obtain ⟨labels,hN,hEq,hL⟩ := verifySixTuttePackedSupports_complete _ _ v E hE h0 hDisjoint hRegion h
        have h := hLeaf labels hN hL
        rw [hEq] at h
        exact h.resolve_right hNo
      | some cert =>
        obtain ⟨p,m',n'⟩ := cert
        obtain ⟨e,hEdge,hm,hn,hNext,hLt⟩ := verifyRankSixTutteOrbitDescent_sound k r m n p m' n' hd
        let E' := E.map (permuteSixLabels e).toEmbedding
        let v' (i : Fin k) := permuteSix e (v i)
        obtain ⟨h0',hDisjoint',hEq⟩ := rankSixPermute_extraLabels e E h0 hDisjoint
        have hNo' : ¬ RankSixHasFivePairs P (insert (0,1) (rankSixCoreOmissions ∪ E')) := by
          intro h
          rw [← hEq] at h
          exact hNo (rankSixHasFivePairs_perm_back code e hEdge _ h)
        obtain ⟨hi',ho'⟩ := rankSixShapeCover_perm r e hEdge v m n m' n' hm hn hi ho
        have hLt' : 64*m'.val+n'.val < w := by rw [← hKey]; exact hLt
        have h := ih _ hLt' m' n' v' E' rfl (by simpa [E'] using hE) h0' hDisjoint'
          (rankSixPermute_tupleRegion code e hEdge v E hRegion) hNext hi' ho' hNo'
        rw [← hEq] at h
        exact rankSixCensusLeaf_perm_of_automorphism code e hEdge _ h
  intro m n v E
  exact keyInduction _ m n v E rfl

/-- Checked shape orbit representatives imply the same universal leaf
obligation, using only verified relabelings and strict descent. -/
theorem rankSix_tutte_orbit_coverage_of_checks {β : Type}
    (add : Fin 128 → β → β) (project : List (Fin 128) → β)
    (hAdd : ∀ q xs, project (q::xs) = add q (project xs))
    (leaf : Nat → β → Bool)
    (hLeaf : ∀ code labels, labels.Nodup → leaf code (project labels) = true →
      RankSixLeafExclusion (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset ∨
      RankSixHasFivePairs (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset)
    (hCheck2 : ∀ r : Fin rankSixCensusGraphRepresentatives.size, ∀ m n : Fin 64,
      (m,n) ∈ rankSixTutteShapes 2 →
      verifyRankSixTutteOrbitShapeAcc add (leaf rankSixCensusGraphRepresentatives[r])
        (project (1::sixTuttePackedCore)) 2 r m n = true)
    (hCheck3 : ∀ r : Fin rankSixCensusGraphRepresentatives.size, ∀ m n : Fin 64,
      (m,n) ∈ rankSixTutteShapes 3 →
      verifyRankSixTutteOrbitShapeAcc add (leaf rankSixCensusGraphRepresentatives[r])
        (project (1::sixTuttePackedCore)) 3 r m n = true) :
    RankSixCensusLeafCoverage := by
  intro r E hE h0 hDisjoint
  dsimp only
  intro _ hNo
  let code := rankSixCensusGraphRepresentatives[r]
  have hApply {k : Nat} (v : Fin k → SixVector) (hRegion : RankSixTupleRegion code v E)
      (hCheck : ∀ m n : Fin 64, (m,n) ∈ rankSixTutteShapes k →
        verifyRankSixTutteOrbitShapeAcc add (leaf code) (project (1::sixTuttePackedCore)) k r m n = true) :
      RankSixLeafExclusion (rankSixCensusPair code) (insert (0,1) (rankSixCoreOmissions ∪ E)) := by
    obtain ⟨⟨m,n⟩,hm,hi,ho⟩ := rankSixTutteEligibleShape r v E hRegion
    exact rankSixTutteOrbitLeaf_of_shape r add project hAdd _ (hLeaf code) hCheck m n v E
      hE h0 hDisjoint hRegion hm hi ho hNo
  rcases rankSix_census_tuple_region code (rankSixCensusRepresentative_det_ne_zero r) E hE h0 hDisjoint hNo
    with ⟨v,hR⟩ | ⟨v,hR⟩
  · exact hApply v hR (hCheck2 r)
  · exact hApply v hR (hCheck3 r)

end PauliTomography

#print axioms PauliTomography.rankSix_tutte_orbit_coverage_of_checks
