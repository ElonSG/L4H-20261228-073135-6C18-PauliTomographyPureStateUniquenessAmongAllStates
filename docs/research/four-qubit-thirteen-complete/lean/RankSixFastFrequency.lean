import RankSixIntrinsicLeaf
import RankSixCensusBridge

open Finset

namespace PauliTomography

private def decodeDirection (n : Nat) : SixVector :=
  fun i => if n.testBit i.val then 1 else 0

private def shortFrequency (i : Fin 7) : SixVector :=
  decodeDirection (![63,62,61,59,55,47,31] i)

private def shortFrequencyMask (i : Fin 7) : Nat :=
  ![140350834813144189858090274002849666664,
    219791764539344301521015686570941504164,
    203903578594104279188430604057323136664,
    200165181901106626874881172877648226664,
    199932441250958913112169924243894146664,
    199931532121666485708973957390815106664,
    199931532107794273608514209501171586664] i

private theorem selectedMask_correct (i : Fin 7) (n : Fin 128) :
    (shortFrequencyMask i).testBit n.val =
      decide ((decodeSixCensusLabel n).1 ≠ 0 ∧
        (decodeSixCensusLabel n).2 = sixDot (shortFrequency i) (decodeSixCensusLabel n).1) :=
  (show ∀ a : Fin 7, ∀ b : Fin 128, (shortFrequencyMask a).testBit b.val =
    decide ((decodeSixCensusLabel b).1 ≠ 0 ∧
      (decodeSixCensusLabel b).2 = sixDot (shortFrequency a) (decodeSixCensusLabel b).1) by
      decide +kernel) i n

private theorem decodedDirection_correct (n : Fin 128) :
    decodeDirection (n.val / 2) = (decodeSixCensusLabel n).1 := by
  funext i
  simp [decodeDirection, decodeSixCensusLabel, Nat.testBit_div_two]

private theorem decodeDirection_xor (a b : Nat) :
    decodeDirection (a ^^^ b) = decodeDirection a + decodeDirection b := by
  funext i
  rw [Pi.add_apply]
  change (if (a ^^^ b).testBit i.val then 1 else 0) =
    (if a.testBit i.val then 1 else 0) + (if b.testBit i.val then 1 else 0)
  rw [Nat.testBit_xor]
  exact (show ∀ x y : Bool, (if xor x y then (1 : ZMod 2) else 0) =
    (if x then 1 else 0) + (if y then 1 else 0) by decide) _ _

/-- Fold a selected sublist by number of labels and binary direction sum. -/
private def selectedStats (mask : Nat) (labels : List (Fin 128)) : Nat × Nat :=
  labels.foldr (fun n stats => if mask.testBit n.val then
    (stats.1 + 1, (n.val / 2) ^^^ stats.2) else stats) (0,0)

private theorem selectedStats_correct (mask : Nat) (labels : List (Fin 128))
    (hlabels : labels.Nodup) :
    let selected := (labels.filter fun n => mask.testBit n.val).toFinset
    (selectedStats mask labels).1 = selected.card ∧
      decodeDirection (selectedStats mask labels).2 =
        ∑ n ∈ selected, (decodeSixCensusLabel n).1 := by
  induction labels with
  | nil =>
    simp only [List.filter_nil, List.toFinset_nil, card_empty, sum_empty, selectedStats,
      List.foldr_nil, true_and]
    funext i
    simp [decodeDirection]
  | cons n labels ih =>
    obtain ⟨hn, hN⟩ := List.nodup_cons.mp hlabels
    obtain ⟨hCard, hSum⟩ := ih hN
    by_cases hBit : mask.testBit n.val = true
    · have hm : n ∉ (labels.filter fun k => mask.testBit k.val).toFinset :=
        fun hm => hn (List.mem_of_mem_filter (List.mem_toFinset.mp hm))
      change (selectedStats mask (n :: labels)).1 =
          ((n :: labels).filter (fun k => mask.testBit k.val)).toFinset.card ∧
        decodeDirection (selectedStats mask (n :: labels)).2 =
          ∑ k ∈ ((n :: labels).filter fun k => mask.testBit k.val).toFinset,
            (decodeSixCensusLabel k).1
      have hFilter : (n :: labels).filter (fun k => mask.testBit k.val) =
          n :: labels.filter (fun k => mask.testBit k.val) := by
        simp [hBit]
      rw [hFilter, List.toFinset_cons, Finset.card_insert_of_notMem hm, Finset.sum_insert hm]
      have hStats : selectedStats mask (n :: labels) =
          ((selectedStats mask labels).1 + 1, (n.val / 2) ^^^ (selectedStats mask labels).2) := by
        simp [selectedStats, hBit]
      rw [hStats, decodeDirection_xor, decodedDirection_correct]
      exact ⟨congrArg (· + 1) hCard, congrArg ((decodeSixCensusLabel n).1 + ·) hSum⟩
    · have hfalse : mask.testBit n.val = false := Bool.eq_false_iff.mpr hBit
      simpa [selectedStats, hfalse] using And.intro hCard hSum

private def testShortGood (labels : List (Fin 128)) (i : Fin 7) : Bool :=
  let stats := selectedStats (shortFrequencyMask i) labels
  decide (stats.1 < 4) || (stats.1 == 4 && stats.2 != 0)

private theorem decodeDirection_ne_zero (n : Nat) (h : n < 64) (hn : n ≠ 0) :
    decodeDirection n ≠ 0 := by
  let j : Fin 64 := ⟨n,h⟩
  exact (show ∀ a : Fin 64, a.val ≠ 0 → decodeDirection a.val ≠ 0 by decide) j hn

private theorem selectedStats_bounded (mask : Nat) (labels : List (Fin 128)) :
    (selectedStats mask labels).2 < 64 := by
  induction labels with
  | nil => exact (show 0 < 64 by decide)
  | cons n labels ih =>
    by_cases hBit : mask.testBit n.val = true
    · have hn : n.val / 2 < 2^6 := by have := n.isLt; omega
      have hb : (selectedStats mask labels).2 < 2^6 := ih
      have hx := Nat.lt_pow_two_of_testBit ((n.val / 2) ^^^ (selectedStats mask labels).2)
        (n := 6) (fun i hi => by
          rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide) hi)),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hi))]
          rfl)
      simpa [selectedStats, hBit] using hx
    · have hfalse : mask.testBit n.val = false := Bool.eq_false_iff.mpr hBit
      simpa [selectedStats, hfalse] using ih

private theorem testShortGood_sound (labels : List (Fin 128)) (hN : labels.Nodup) (i : Fin 7)
    (h : testShortGood labels i = true) :
    rankSixGoodFrequency (labels.map decodeSixCensusLabel).toFinset (shortFrequency i) := by
  let kept := (labels.filter fun n => (shortFrequencyMask i).testBit n.val).toFinset
  let T := (labels.map decodeSixCensusLabel).toFinset
  let stats := selectedStats (shortFrequencyMask i) labels
  have hMap : rankSixSelectedLabels T (shortFrequency i) = kept.map sixCensusLabelEquiv.toEmbedding := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqT, hq0, hqf⟩ := rankSixSelectedLabels_mem.mp hq
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hqT)
      exact mem_map.mpr ⟨n, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hn, by rw [selectedMask_correct]; exact decide_eq_true ⟨hq0, hqf⟩⟩), rfl⟩
    · intro hq
      obtain ⟨n, hn, rfl⟩ := mem_map.mp hq
      have hs := List.mem_filter.mp (List.mem_toFinset.mp hn)
      have hb := hs.2
      rw [selectedMask_correct] at hb
      exact rankSixSelectedLabels_mem.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨n, hs.1, rfl⟩), of_decide_eq_true hb⟩
  obtain ⟨hCard, hSum⟩ := selectedStats_correct (shortFrequencyMask i) labels hN
  have hDirCard : (selectedSixDirections T (shortFrequency i)).card = stats.1 := by
    rw [selectedSixDirections_card_eq, hMap, card_map]
    exact hCard.symm
  have hDirSum : ∑ q ∈ selectedSixDirections T (shortFrequency i), q = decodeDirection stats.2 := by
    rw [selectedSixDirections_sum_eq, hMap, sum_map]
    exact hSum.symm
  change (decide (stats.1 < 4) || (stats.1 == 4 && stats.2 != 0)) = true at h
  change rankSixGoodFrequency T (shortFrequency i)
  rw [rankSixGoodFrequency, hDirCard, hDirSum]
  rcases Bool.or_eq_true_iff.mp h with hSmall | hFour
  · have hlt : stats.1 < 4 := of_decide_eq_true hSmall
    exact ⟨by omega, Or.inl hlt⟩
  · obtain ⟨hEq, hNonzero⟩ := Bool.and_eq_true_iff.mp hFour
    have he : stats.1 = 4 := beq_iff_eq.mp hEq
    exact ⟨he.le, Or.inr (decodeDirection_ne_zero _ (selectedStats_bounded _ _)
      (bne_iff_ne.mp hNonzero))⟩

def verifyRankSixPackedLeaf (code : Nat) (labels : List (Fin 128)) : Bool :=
  let cases := List.finRange 7
  cases.any (testShortGood labels) ||
    verifySixCensusFrequencies (rankSixCensusPair code)
      ((cases.map shortFrequency) ++ ((List.range 64).map decodeDirection))
      (labels.map decodeSixCensusLabel)

theorem verifyRankSixPackedLeaf_sound (code : Nat)
    (labels : List (Fin 128)) (hN : labels.Nodup)
    (h : verifyRankSixPackedLeaf code labels = true) :
    RankSixLeafExclusion (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset := by
  rcases Bool.or_eq_true_iff.mp h with hFast | hSlow
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hFast
    exact Or.inl ⟨shortFrequency i, testShortGood_sound labels hN i hi⟩
  · exact verifySixCensusFrequencies_sound _ _ _ (hN.map sixCensusLabelEquiv.injective) hSlow

/-- Evaluate a finite region's encoded candidate, including any extra
supports the region admits with five disjoint pairs. -/
def verifyRankSixPackedTutteLeaf (code : Nat) (labels : List (Fin 128)) : Bool :=
  verifyRankSixPackedLeaf code labels ||
    sixCensusMatchingPrune (fun x y => decide (rankSixCensusPair code x.1 y.1 ≠ 0))
      (labels.map decodeSixCensusLabel)

theorem verifyRankSixPackedTutteLeaf_sound (code : Nat) (labels : List (Fin 128))
    (hN : labels.Nodup) (h : verifyRankSixPackedTutteLeaf code labels = true) :
    RankSixLeafExclusion (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset ∨
      RankSixHasFivePairs (rankSixCensusPair code) (labels.map decodeSixCensusLabel).toFinset := by
  rcases Bool.or_eq_true_iff.mp h with hFrequency | hPairs
  · exact Or.inl (verifyRankSixPackedLeaf_sound code labels hN hFrequency)
  · exact Or.inr (sixCensusMatchingPrune_sound (rankSixCensusPair code) _
      (fun _ _ h => of_decide_eq_true h) _ (hN.map sixCensusLabelEquiv.injective) hPairs)

/-- The common seven frequencies through a packed count and XOR,
followed by the general kernel-checked frequency rule. -/
def verifyRankSixChartLeaf (code : Nat) (labels : List SixFibreLabel) : Bool :=
  verifyRankSixPackedLeaf code (labels.map sixCensusLabelEquiv.symm)

theorem verifyRankSixChartLeaf_sound (code : Nat)
    (labels : List SixFibreLabel) (hN : labels.Nodup)
    (h : verifyRankSixChartLeaf code labels = true) :
    RankSixLeafExclusion (rankSixCensusPair code) labels.toFinset := by
  have hb := verifyRankSixPackedLeaf_sound code _
    (hN.map sixCensusLabelEquiv.symm.injective) h
  simpa [List.map_map, Function.comp_def,
    show ∀ q, decodeSixCensusLabel (sixCensusLabelEquiv.symm q) = q from
      sixCensusLabelEquiv.apply_symm_apply] using hb

/-- A finite region may contain extra charts that have five disjoint pairs.
Check those through the same verified matching rule used in prefix search. -/
def verifyRankSixTutteLeaf (code : Nat) (labels : List SixFibreLabel) : Bool :=
  verifyRankSixChartLeaf code labels ||
    sixCensusMatchingPrune (fun x y => decide (rankSixCensusPair code x.1 y.1 ≠ 0)) labels

theorem verifyRankSixTutteLeaf_sound (code : Nat) (labels : List SixFibreLabel)
    (hN : labels.Nodup) (h : verifyRankSixTutteLeaf code labels = true) :
    RankSixLeafExclusion (rankSixCensusPair code) labels.toFinset ∨
      RankSixHasFivePairs (rankSixCensusPair code) labels.toFinset := by
  rcases Bool.or_eq_true_iff.mp h with hFrequency | hPairs
  · exact Or.inl (verifyRankSixChartLeaf_sound code labels hN hFrequency)
  · exact Or.inr (sixCensusMatchingPrune_sound (rankSixCensusPair code) _
      (fun _ _ h => of_decide_eq_true h) labels hN hPairs)

end PauliTomography

#print axioms PauliTomography.verifyRankSixTutteLeaf_sound
#print axioms PauliTomography.verifyRankSixPackedTutteLeaf_sound
