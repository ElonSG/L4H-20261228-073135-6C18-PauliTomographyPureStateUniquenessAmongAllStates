import RankSixTutteFiniteRegions
import RankSixPhysicalLabelMask

open Finset

namespace PauliTomography

/-- Include-or-skip traversal of the indicated sizes, with the length
bound preventing descent when a branch has too few candidates. -/
def verifySixTutteChooseAcc {α β : Type*} (add : α → β → β) (leaf : β → Bool) (need : Nat)
    (chosenSoFar : β) (candidates : List α) : Bool :=
  match need,candidates with
  | 0,_ => leaf chosenSoFar
  | _+1,[] => true
  | n+1,x::xs =>
    if xs.length < n then true else
      verifySixTutteChooseAcc add leaf n (add x chosenSoFar) xs &&
      verifySixTutteChooseAcc add leaf (n+1) chosenSoFar xs

def verifySixTutteChoose {α : Type*} (leaf : List α → Bool) (need : Nat) :=
  verifySixTutteChooseAcc List.cons leaf need

private theorem rankSixTutteChoose_contains {α : Type*} [DecidableEq α]
    (leaf : List α → Bool) (E : Finset α) (chosenSoFar candidates : List α)
    (hN : candidates.Nodup) :
    verifySixTutteChoose leaf E.card chosenSoFar candidates = true →
    (∀ x ∈ E, x ∈ candidates) →
    ∃ chosen : List α, chosen.toFinset = E ∧ chosen.Nodup ∧ leaf (chosen ++ chosenSoFar) = true := by
  induction candidates generalizing E chosenSoFar with
  | nil =>
    intro hLeaf hMem
    have hE : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hMem x hx)
    subst E
    exact ⟨[],rfl,List.nodup_nil,by simpa [verifySixTutteChoose,verifySixTutteChooseAcc] using hLeaf⟩
  | cons x xs ih =>
    intro hLeaf hMem
    have hn := (List.nodup_cons.mp hN).2
    by_cases hE : E = ∅
    · subst E
      exact ⟨[],rfl,List.nodup_nil,by simpa [verifySixTutteChoose,verifySixTutteChooseAcc] using hLeaf⟩
    · have hp : 0 < E.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)
      let n := E.card - 1
      have he : E.card = n+1 := by dsimp [n]; omega
      have hLe : E.card ≤ xs.length+1 := by
        have hSub : E ⊆ (x :: xs).toFinset := fun y hy => List.mem_toFinset.mpr (hMem y hy)
        exact (Finset.card_le_card hSub).trans (by rw [List.toFinset_card_of_nodup hN]; rfl)
      rw [he,verifySixTutteChoose,verifySixTutteChooseAcc,ite_eq_right (show ¬ xs.length < n by omega),Bool.and_eq_true] at hLeaf
      by_cases hx : x ∈ E
      · have hc : (E.erase x).card = n := by rw [Finset.card_erase_of_mem hx]
        have hrest (y : α) (hy : y ∈ E.erase x) : y ∈ xs :=
          (List.mem_cons.mp (hMem y (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
        obtain ⟨ys,hys,hyN,hyL⟩ := ih (E.erase x) (x::chosenSoFar) hn (hc.symm ▸ hLeaf.1) hrest
        have hxy : x ∉ ys := by
          intro h
          have hm := List.mem_toFinset.mpr h
          rw [hys] at hm
          exact (mem_erase.mp hm).1 rfl
        refine ⟨ys ++ [x],?_,hyN.append (by simp) (by
          intro a ha hb
          rcases List.mem_singleton.mp hb with rfl
          exact hxy ha),?_⟩
        · rw [List.toFinset_append,hys,show ([x] : List α).toFinset = {x} by simp,Finset.union_comm,
            Finset.singleton_union,Finset.insert_erase hx]
        · simpa only [List.append_assoc,List.singleton_append] using hyL
      · have hrest (y : α) (hy : y ∈ E) : y ∈ xs :=
          (List.mem_cons.mp (hMem y hy)).resolve_left (fun h => hx (h ▸ hy))
        exact ih E chosenSoFar hn (he.symm ▸ hLeaf.2) hrest

private def rankSixTutteSeedList : List SixFibreLabel :=
  (0,1) :: (List.finRange 6).map fun i => (sixUnit i,0)

private theorem rankSixTutteSeedList_nodup : rankSixTutteSeedList.Nodup := by decide
private theorem rankSixTutteSeedList_toFinset : rankSixTutteSeedList.toFinset = sixCensusSeed := by decide

private def rankSixTuttePool {k : Nat} (code : Nat) (v : Fin k → SixVector) :
    List SixFibreLabel × List SixFibreLabel × List SixFibreLabel :=
  let Q := rankSixTupleSpace v
  let outside (q : SixFibreLabel) := rankSixTupleOutside code v q.1
  let inside (q : SixFibreLabel) := !outside q && decide (q.1 ∈ Q)
  (sixCensusCandidates.filter inside,
    sixCensusCandidates.filter (fun q => !outside q && !decide (q.1 ∈ Q)),
    sixCensusCandidates.filter outside)

def sixTutteRegionCountsOK (k nIn nOut baseIn baseOut : Nat) : Bool :=
  decide ((k = 2 ∧
      ((baseOut + nOut ≤ 2 ∧ baseIn + nIn ≥ 5 ∧ nOut = 0) ∨
        (baseOut + nOut ≤ 3 ∧ baseIn + nIn ≥ 6 ∧ nOut ≤ 1))) ∨
    (k = 3 ∧ nOut ≤ 1 ∧
      ((baseOut + nOut ≤ 3 ∧ baseIn + nIn ≥ 9) ∨
        (baseOut + nOut ≤ 4 ∧ baseIn + nIn ≥ 8))))

/-- Enumerate extra labels split into the generated space, the rest
of its orthogonal complement and the outside pool. Only the sizes
compatible with the four Tutte regions enter the leaf checker. -/
def verifySixTutteSupports {k : Nat} (leaf : List SixFibreLabel → Bool)
    (code : Nat) (v : Fin k → SixVector) : Bool :=
  let (baseIn,baseOut,_) := rankSixTutteCounts code v ∅
  let (inside,middle,outside) := rankSixTuttePool code v
  (List.range 2).all fun nOut =>
    (List.range (7-nOut)).all fun nIn =>
      if sixTutteRegionCountsOK k nIn nOut baseIn baseOut then
        verifySixTutteChoose (fun out =>
          verifySixTutteChoose (fun mid => verifySixTutteChoose leaf nIn mid inside)
            (6 - nOut - nIn) out middle)
          nOut rankSixTutteSeedList outside
      else true

theorem tupleRegion_iso {k : Nat} (code : Nat) (v : Fin k → SixVector)
    (hIso : ∀ i j, rankSixCensusPair code (v i) (v j) = 0)
    (x : SixVector) (hx : x ∈ rankSixTupleSpace v) :
    rankSixTupleOutside code v x = false := by
  obtain ⟨c,_,rfl⟩ := mem_image.mp hx
  rw [rankSixTupleOutside,List.any_eq_false]
  intro j _
  rw [decide_eq_true_eq,not_ne_iff,← rankSixCensusBilin_apply]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  simp [rankSixCensusBilin_apply,hIso]

private theorem rankSixTuttePool_contains {k : Nat} (code : Nat)
    (v : Fin k → SixVector) (hIso : ∀ i j, rankSixCensusPair code (v i) (v j) = 0)
    (E : Finset SixFibreLabel) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions) :
    let Q := rankSixTupleSpace v
    let EIn := E.filter (fun q => q.1 ∈ Q)
    let EOut := E.filter (fun q => rankSixTupleOutside code v q.1 = true)
    let EMid := E.filter (fun q => q.1 ∉ Q ∧ rankSixTupleOutside code v q.1 = false)
    let (inside,middle,outside) := rankSixTuttePool code v
    (∀ q ∈ EIn, q ∈ inside) ∧ (∀ q ∈ EMid, q ∈ middle) ∧ (∀ q ∈ EOut, q ∈ outside) := by
  dsimp only
  have hSub (q : SixFibreLabel) (hq : q ∈ E) : q ∈ sixCensusCandidates :=
    (mem_sixCensusCandidates q).mpr ⟨h0 q hq,fun h => Finset.disjoint_left.mp hDisjoint hq h⟩
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨hm,hi⟩ := mem_filter.mp hq
    exact List.mem_filter.mpr ⟨hSub q hm,by simp [hi,tupleRegion_iso code v hIso q.1 hi]⟩
  · intro q hq
    obtain ⟨hm,hi,ho⟩ := mem_filter.mp hq
    exact List.mem_filter.mpr ⟨hSub q hm,by simp [hi,ho]⟩
  · intro q hq
    obtain ⟨hm,ho⟩ := mem_filter.mp hq
    exact List.mem_filter.mpr ⟨hSub q hm,ho⟩

/-- Every support in the region is covered by the traversal. -/
theorem verifySixTutteSupports_complete {k : Nat} (leaf : List SixFibreLabel → Bool)
    (code : Nat) (v : Fin k → SixVector) (E : Finset SixFibreLabel)
    (hE : E.card = 6) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions) (hRegion : RankSixTupleRegion code v E)
    (hCheck : verifySixTutteSupports leaf code v = true) :
    ∃ labels : List SixFibreLabel,
      labels.Nodup ∧ labels.toFinset = insert (0,1) (rankSixCoreOmissions ∪ E) ∧
      leaf labels = true := by
  classical
  rcases hRegion with ⟨_,hIso,hCounts⟩
  let Q := rankSixTupleSpace v
  let EIn := E.filter (fun q => q.1 ∈ Q)
  let EMid := E.filter (fun q => q.1 ∉ Q ∧ rankSixTupleOutside code v q.1 = false)
  let EOut := E.filter (fun q => rankSixTupleOutside code v q.1 = true)
  have hSubIn : EIn ⊆ E := fun _ h => (mem_filter.mp h).1
  have hSubMid : EMid ⊆ E := fun _ h => (mem_filter.mp h).1
  have hSubOut : EOut ⊆ E := fun _ h => (mem_filter.mp h).1
  have hInMid : Disjoint EIn EMid := by
    rw [Finset.disjoint_left]
    exact fun _ hi hm => (mem_filter.mp hm).2.1 (mem_filter.mp hi).2
  have hInOut : Disjoint EIn EOut := by
    rw [Finset.disjoint_left]
    intro q hi ho
    exact Bool.false_ne_true ((tupleRegion_iso code v hIso q.1 (mem_filter.mp hi).2).symm.trans
      (mem_filter.mp ho).2)
  have hMidOut : Disjoint EMid EOut := by
    rw [Finset.disjoint_left]
    exact fun _ hm ho => Bool.false_ne_true ((mem_filter.mp hm).2.2.symm.trans (mem_filter.mp ho).2)
  have hUnion : EIn ∪ (EMid ∪ EOut) = E := by
    ext q
    simp only [mem_union,EIn,EMid,EOut,mem_filter]
    constructor
    · rintro (h | h | h) <;> exact h.1
    · intro h
      by_cases hi : q.1 ∈ Q
      · exact Or.inl ⟨h,hi⟩
      · cases rankSixTupleOutside code v q.1
        · exact Or.inr (Or.inl ⟨h,hi,rfl⟩)
        · exact Or.inr (Or.inr ⟨h,rfl⟩)
  have hTotal : EIn.card + (EMid.card + EOut.card) = 6 := by
    rw [← card_union_of_disjoint hMidOut,← card_union_of_disjoint (disjoint_union_right.mpr ⟨hInMid,hInOut⟩),
      hUnion,hE]
  have hout : EOut.card < 2 := by
    rcases hCounts with ⟨_,⟨_,_,h⟩ | ⟨_,_,h⟩⟩ | ⟨_,h,_⟩ <;>
       first | (change EOut.card = 0 at h; omega) | (change EOut.card ≤ 1 at h; omega)
  have hin : EIn.card < 7-EOut.card := by omega
  have hOK : sixTutteRegionCountsOK k EIn.card EOut.card
      (rankSixTutteCounts code v ∅).1 (rankSixTutteCounts code v ∅).2.1 = true := by
    have cardIn :
        ((rankSixCoreOmissions ∪ E).filter fun q => q.1 ∈ Q).card =
        (rankSixCoreOmissions.filter fun q => q.1 ∈ Q).card + EIn.card := by
      rw [Finset.filter_union,card_union_of_disjoint]
      exact hDisjoint.symm.mono (Finset.filter_subset _ _) hSubIn
    have cardOut :
        ((rankSixCoreOmissions ∪ E).filter fun q => rankSixTupleOutside code v q.1 = true).card =
        (rankSixCoreOmissions.filter fun q => rankSixTupleOutside code v q.1 = true).card + EOut.card := by
      rw [Finset.filter_union,card_union_of_disjoint]
      exact hDisjoint.symm.mono (Finset.filter_subset _ _) hSubOut
    simpa only [sixTutteRegionCountsOK,decide_eq_true_eq,rankSixTutteCounts,Finset.union_empty,Q,
      cardIn,cardOut] using hCounts
  have h1 := List.all_eq_true.mp hCheck EOut.card (List.mem_range.mpr hout)
  have h2 := List.all_eq_true.mp h1 EIn.card (List.mem_range.mpr hin)
  obtain ⟨hi,hm,ho⟩ := rankSixTuttePool_contains code v hIso E h0 hDisjoint
  let inside := (rankSixTuttePool code v).1
  let middle := (rankSixTuttePool code v).2.1
  let outside := (rankSixTuttePool code v).2.2
  have hMidLength : 6 - EOut.card - EIn.card = EMid.card := by omega
  change (if sixTutteRegionCountsOK k EIn.card EOut.card
      (rankSixTutteCounts code v ∅).1 (rankSixTutteCounts code v ∅).2.1 then
    verifySixTutteChoose (fun out =>
      verifySixTutteChoose (fun mid => verifySixTutteChoose leaf EIn.card mid inside)
        (6 - EOut.card - EIn.card) out middle)
      EOut.card rankSixTutteSeedList outside else true) = true at h2
  rw [ite_eq_left hOK] at h2
  rw [hMidLength] at h2
  obtain ⟨os,hos,hon,hoC⟩ := rankSixTutteChoose_contains _ EOut _ outside
    (by dsimp [outside,rankSixTuttePool]; exact sixCensusCandidates_nodup.filter _) h2 ho
  obtain ⟨ms,hms,hmn,hmC⟩ := rankSixTutteChoose_contains _ EMid _ middle
    (by dsimp [middle,rankSixTuttePool]; exact sixCensusCandidates_nodup.filter _) hoC hm
  obtain ⟨is,his,hin',hiC⟩ := rankSixTutteChoose_contains leaf EIn _ inside
    (by dsimp [inside,rankSixTuttePool]; exact sixCensusCandidates_nodup.filter _) hmC hi
  use is ++ (ms ++ (os ++ rankSixTutteSeedList))
  refine ⟨?_,?_,hiC⟩
  · have hSeed : Disjoint E sixCensusSeed := by
      rw [Finset.disjoint_left]
      intro q hq h
      rcases mem_insert.mp h with rfl | h
      · exact h0 _ hq rfl
      · exact Finset.disjoint_left.mp hDisjoint hq h
    have disj {l r : List SixFibreLabel} (h : Disjoint l.toFinset r.toFinset) : l.Disjoint r :=
      fun a ha hb => Finset.disjoint_left.mp h (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
    apply hin'.append (hmn.append (hon.append rankSixTutteSeedList_nodup _) _) _
    · apply disj
      rw [hos,rankSixTutteSeedList_toFinset]
      exact hSeed.mono_left hSubOut
    · apply disj
      rw [List.toFinset_append,hms,hos,rankSixTutteSeedList_toFinset,disjoint_union_right]
      exact ⟨hMidOut,hSeed.mono_left hSubMid⟩
    · apply disj
      rw [List.toFinset_append,List.toFinset_append,his,hms,hos,rankSixTutteSeedList_toFinset,
        disjoint_union_right,disjoint_union_right]
      exact ⟨hInMid,hInOut,hSeed.mono_left hSubIn⟩
  · rw [List.toFinset_append,List.toFinset_append,List.toFinset_append,his,hms,hos,
      rankSixTutteSeedList_toFinset,← union_assoc EMid EOut sixCensusSeed,← union_assoc EIn (EMid ∪ EOut) sixCensusSeed,hUnion,sixCensusSeed,union_insert,
      union_comm]


private theorem verifySixTutteChoose_map {α β : Type} (f : α → β)
    (leaf : List β → Bool) (need : Nat) (chosenSoFar candidates : List α) :
    verifySixTutteChoose leaf need (chosenSoFar.map f) (candidates.map f) =
      verifySixTutteChoose (fun labels => leaf (labels.map f)) need chosenSoFar candidates := by
  induction candidates generalizing need chosenSoFar with
  | nil => cases need <;> rfl
  | cons a rest ih =>
    cases need with
    | zero => rfl
    | succ n =>
      simp only [List.map_cons,verifySixTutteChoose,verifySixTutteChooseAcc,List.length_map]
      simp only [verifySixTutteChoose] at ih
      rw [← List.map_cons,ih,ih]

/-- The packed support checker encodes each pool once and passes the
packed labels directly to the leaf. -/
def verifySixTuttePackedSupports {k : Nat} (leaf : List (Fin 128) → Bool)
    (code : Nat) (v : Fin k → SixVector) : Bool :=
  let (baseIn,baseOut,_) := rankSixTutteCounts code v ∅
  let (inside,middle,outside) := rankSixTuttePool code v
  let pack := sixCensusLabelEquiv.symm
  let inside := inside.map pack
  let middle := middle.map pack
  let outside := outside.map pack
  (List.range 2).all fun nOut =>
    (List.range (7-nOut)).all fun nIn =>
      if sixTutteRegionCountsOK k nIn nOut baseIn baseOut then
        verifySixTutteChoose (fun out =>
          verifySixTutteChoose (fun mid => verifySixTutteChoose leaf nIn mid inside)
            (6 - nOut - nIn) out middle)
          nOut (rankSixTutteSeedList.map pack) outside
      else true

theorem verifySixTuttePackedSupports_eq {k : Nat} (leaf : List (Fin 128) → Bool)
    (code : Nat) (v : Fin k → SixVector) :
    verifySixTuttePackedSupports leaf code v =
      verifySixTutteSupports (fun labels => leaf (labels.map sixCensusLabelEquiv.symm)) code v := by
  simp only [verifySixTuttePackedSupports, verifySixTutteSupports]
  unfold rankSixTuttePool
  simp only [verifySixTutteChoose_map]
/-- Every support in the region is covered by the packed traversal. -/
theorem verifySixTuttePackedSupports_complete {k : Nat} (leaf : List (Fin 128) → Bool)
    (code : Nat) (v : Fin k → SixVector) (E : Finset SixFibreLabel)
    (hE : E.card = 6) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions) (hRegion : RankSixTupleRegion code v E)
    (hCheck : verifySixTuttePackedSupports leaf code v = true) :
    ∃ labels : List (Fin 128),
      labels.Nodup ∧ (labels.map decodeSixCensusLabel).toFinset =
        insert (0,1) (rankSixCoreOmissions ∪ E) ∧ leaf labels = true := by
  rw [verifySixTuttePackedSupports_eq] at hCheck
  obtain ⟨labels,hN,hT,hL⟩ :=
    verifySixTutteSupports_complete _ code v E hE h0 hDisjoint hRegion hCheck
  refine ⟨labels.map sixCensusLabelEquiv.symm,hN.map sixCensusLabelEquiv.symm.injective,?_,hL⟩
  simpa [List.map_map,Function.comp_def,
    show ∀ q, decodeSixCensusLabel (sixCensusLabelEquiv.symm q) = q from
      sixCensusLabelEquiv.apply_symm_apply] using hT


def sixTuttePackedCore : List (Fin 128) := [2,4,8,16,32,64]

def sixTuttePackedCandidates : List (Fin 128) :=
  (List.finRange 128).filter fun n =>
    decide (2 ≤ n.val) && !(sixTuttePackedCore.contains n)

private theorem sixTuttePackedCandidates_eq :
    sixTuttePackedCandidates = sixCensusCandidates.map sixCensusLabelEquiv.symm := by decide +kernel

private theorem sixTuttePackedCore_toLabels :
    sixTuttePackedCore.map decodeSixCensusLabel = rankSixTutteSeedList.tail := by decide

private theorem sixTuttePackedCore_card (p : SixFibreLabel → Bool) :
    (sixTuttePackedCore.filter (fun q => p (decodeSixCensusLabel q))).length =
      (rankSixCoreOmissions.filter (fun q => p q = true)).card := by
  change (sixTuttePackedCore.filter (p ∘ decodeSixCensusLabel)).length = _
  rw [← List.length_map (f := decodeSixCensusLabel),← List.filter_map,
    sixTuttePackedCore_toLabels,← List.toFinset_card_of_nodup
      ((rankSixTutteSeedList_nodup.tail).filter p)]
  congr 1
  have hCore : rankSixTutteSeedList.tail.toFinset = rankSixCoreOmissions := by decide
  ext q
  simp only [List.mem_toFinset,List.mem_filter,Finset.mem_filter,← hCore]

/-- Packed search using externally supplied membership tests. The
tests are evaluated at pool construction, once for each packed
candidate. An optional isotropy guard belongs to the caller. -/
def verifySixTutteClassifiedAcc {β : Type} (add : Fin 128 → β → β)
    (leaf : β → Bool) (seed : β) (k : Nat) (inSpace isOutside : Fin 128 → Bool) : Bool :=
  let baseIn := (sixTuttePackedCore.filter inSpace).length
  let baseOut := (sixTuttePackedCore.filter isOutside).length
  let inside := sixTuttePackedCandidates.filter (fun q => !isOutside q && inSpace q)
  let middle := sixTuttePackedCandidates.filter (fun q => !isOutside q && !inSpace q)
  let outside := sixTuttePackedCandidates.filter isOutside
  (List.range 2).all fun nOut =>
    (List.range (7-nOut)).all fun nIn =>
      if sixTutteRegionCountsOK k nIn nOut baseIn baseOut then
        verifySixTutteChooseAcc add (fun out =>
          verifySixTutteChooseAcc add (fun mid => verifySixTutteChooseAcc add leaf nIn mid inside)
            (6 - nOut - nIn) out middle)
          nOut seed outside
      else true

def verifySixTuttePackedClassified (leaf : List (Fin 128) → Bool)
    (k : Nat) (inSpace isOutside : Fin 128 → Bool) : Bool :=
  verifySixTutteClassifiedAcc List.cons leaf (1 :: sixTuttePackedCore) k inSpace isOutside

theorem verifySixTuttePackedClassified_eq {k : Nat} (leaf : List (Fin 128) → Bool)
    (code : Nat) (v : Fin k → SixVector)
    (inSpace isOutside : Fin 128 → Bool)
    (hIn : ∀ q, inSpace q = decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v))
    (hOut : ∀ q, isOutside q = rankSixTupleOutside code v (decodeSixCensusLabel q).1) :
    verifySixTuttePackedClassified leaf k inSpace isOutside =
      verifySixTuttePackedSupports leaf code v := by
  have hInEq : inSpace = fun q => decide ((decodeSixCensusLabel q).1 ∈ rankSixTupleSpace v) := funext hIn
  have hOutEq : isOutside = fun q => rankSixTupleOutside code v (decodeSixCensusLabel q).1 := funext hOut
  have hSeed : 1 :: sixTuttePackedCore = rankSixTutteSeedList.map sixCensusLabelEquiv.symm := by decide
  have hCardIn := sixTuttePackedCore_card (fun q => decide (q.1 ∈ rankSixTupleSpace v))
  simp only [decide_eq_true_eq] at hCardIn
  have hCardOut := sixTuttePackedCore_card (fun q => rankSixTupleOutside code v q.1)
  have hDecode (q : SixFibreLabel) : decodeSixCensusLabel (sixCensusLabelEquiv.symm q) = q :=
    sixCensusLabelEquiv.apply_symm_apply q
  simp only [verifySixTuttePackedClassified, verifySixTutteClassifiedAcc, verifySixTutteChoose, verifySixTuttePackedSupports,
    rankSixTutteCounts, rankSixTuttePool, Finset.union_empty, hInEq, hOutEq,
    sixTuttePackedCandidates_eq, hCardIn, hCardOut,
    List.filter_map, Function.comp_def, hDecode, hSeed]


theorem verifySixTutteChooseAcc_congr {α β γ : Type*}
    (addB : α → β → β) (addC : α → γ → γ) (f : β → γ)
    (hAdd : ∀ q acc, f (addB q acc) = addC q (f acc))
    (leafB : β → Bool) (leafC : γ → Bool) (hLeaf : ∀ acc, leafB acc = leafC (f acc))
    (need : Nat) (seed : β) (candidates : List α) :
    verifySixTutteChooseAcc addB leafB need seed candidates =
      verifySixTutteChooseAcc addC leafC need (f seed) candidates := by
  induction candidates generalizing need seed with
  | nil => cases need <;> simp [verifySixTutteChooseAcc,hLeaf]
  | cons q qs ih =>
    cases need with
    | zero => exact hLeaf seed
    | succ k => simp only [verifySixTutteChooseAcc,ih,hAdd]

private def sixTutteMaskAdd (q : Fin 128) (acc : Nat × List (Fin 128)) :
    Nat × List (Fin 128) :=
  ((1 <<< q.val) ||| acc.1,q :: acc.2)

private def sixTutteMaskOfList (labels : List (Fin 128)) : Nat × List (Fin 128) :=
  (rankSixPhysicalLabelsMask labels, labels)

/-- Carry a presence mask along with the accumulated label list. The
wide fallback can still use exactly the original ordered list. -/
def verifySixTutteMaskedClassified (leaf : Nat → List (Fin 128) → Bool)
    (k : Nat) (inSpace isOutside : Fin 128 → Bool) : Bool :=
  verifySixTutteClassifiedAcc sixTutteMaskAdd (fun p => leaf p.1 p.2)
    (sixTutteMaskOfList (1 :: sixTuttePackedCore)) k inSpace isOutside

theorem verifySixTutteClassifiedAcc_eq {β : Type}
    (add : Fin 128 → β → β) (project : List (Fin 128) → β)
    (hAdd : ∀ q xs, project (q :: xs) = add q (project xs))
    (leaf : β → Bool) (k : Nat) (inSpace isOutside : Fin 128 → Bool) :
    verifySixTutteClassifiedAcc add leaf (project (1 :: sixTuttePackedCore)) k inSpace isOutside =
      verifySixTuttePackedClassified (fun labels => leaf (project labels)) k inSpace isOutside := by
  simp only [verifySixTuttePackedClassified,verifySixTutteClassifiedAcc]
  apply congrArg (List.all (List.range 2))
  funext nOut
  apply congrArg (List.all (List.range (7-nOut)))
  funext nIn
  split
  · symm
    apply verifySixTutteChooseAcc_congr List.cons add project hAdd
    intro acc
    apply verifySixTutteChooseAcc_congr List.cons add project hAdd
    intro acc
    apply verifySixTutteChooseAcc_congr List.cons add project hAdd
    intro _
    rfl
  · rfl

theorem verifySixTutteMaskedClassified_eq (leaf : Nat → List (Fin 128) → Bool)
    (k : Nat) (inSpace isOutside : Fin 128 → Bool) :
    verifySixTutteMaskedClassified leaf k inSpace isOutside =
      verifySixTuttePackedClassified (fun labels => leaf (rankSixPhysicalLabelsMask labels) labels)
        k inSpace isOutside :=
  verifySixTutteClassifiedAcc_eq sixTutteMaskAdd sixTutteMaskOfList (fun _ _ => rfl)
    (fun p => leaf p.1 p.2) k inSpace isOutside

end PauliTomography

#print axioms PauliTomography.verifySixTuttePackedClassified_eq
#print axioms PauliTomography.verifySixTutteMaskedClassified_eq
