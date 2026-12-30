import RankSixNormalizedExclusion
import RankSixIntrinsicMatching

open Finset

namespace PauliTomography

private def censusLeafSelected (u : SixVector) (labels : List SixFibreLabel) : List SixFibreLabel :=
  labels.filter fun q => decide (q.1 ≠ 0 ∧ q.2 = sixDot u q.1)

private theorem censusLeafSelected_toFinset (u : SixVector) (labels : List SixFibreLabel) :
    (censusLeafSelected u labels).toFinset = rankSixSelectedLabels labels.toFinset u := by
  ext q
  simp [censusLeafSelected, rankSixSelectedLabels_mem]

def censusLeafFrequency
    (pair : SixVector → SixVector → ZMod 2) (labels : List SixFibreLabel) (u : SixVector) : Bool :=
  let selected := censusLeafSelected u labels
  let count := selected.length
  let edge := fun q r : SixFibreLabel => decide (pair q.1 r.1 ≠ 0)
  decide (count < 4) ||
    (count == 4 && decide ((∑ q ∈ selected.toFinset, q.1) ≠ 0)) ||
    (decide (4 ≤ count ∧ count ≤ 7) &&
      selected.any (fun q =>
        selected.any (edge q) &&
        (sixCensusFindMatching edge count (count - 4) (selected.erase q)).isSome))

theorem censusLeafFrequency_sound
    (pair : SixVector → SixVector → ZMod 2) (labels : List SixFibreLabel)
    (hlabels : labels.Nodup) (u : SixVector)
    (h : censusLeafFrequency pair labels u = true) :
    RankSixLeafExclusion pair labels.toFinset := by
  let T := labels.toFinset
  let V := censusLeafSelected u labels
  let n := V.length
  let edge := fun q r : SixFibreLabel => decide (pair q.1 r.1 ≠ 0)
  have hV : V.toFinset = rankSixSelectedLabels T u := censusLeafSelected_toFinset u labels
  have hN : V.Nodup := hlabels.filter _
  have hcard : (selectedSixDirections T u).card = n := by
    rw [selectedSixDirections_card_eq, ← hV, List.toFinset_card_of_nodup hN]
  have hm (q : SixFibreLabel) (hq : q ∈ V) : q ∈ rankSixSelectedLabels T u := by
    rw [← hV]
    exact List.mem_toFinset.mpr hq
  have hd (q : SixFibreLabel) (hq : q ∈ V) : q.1 ∈ selectedSixDirections T u := by
    obtain ⟨hT, hnz, hf⟩ := rankSixSelectedLabels_mem.mp (hm q hq)
    unfold selectedSixDirections
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hT, hnz, hf⟩, rfl⟩
  change ((decide (n < 4) || (n == 4 && decide ((∑ q ∈ V.toFinset, q.1) ≠ 0))) ||
    (decide (4 ≤ n ∧ n ≤ 7) &&
      V.any (fun q => V.any (edge q) &&
        (sixCensusFindMatching edge n (n - 4) (V.erase q)).isSome))) = true at h
  rcases Bool.or_eq_true_iff.mp h with hgood | htight
  · left
    use u
    rcases Bool.or_eq_true_iff.mp hgood with hsmall | hsum
    · have hlt : n < 4 := of_decide_eq_true hsmall
      change rankSixGoodFrequency T u
      rw [rankSixGoodFrequency, hcard]
      exact ⟨by omega, Or.inl (by omega)⟩
    · obtain ⟨hfour, hs⟩ := Bool.and_eq_true_iff.mp hsum
      have he : n = 4 := beq_iff_eq.mp hfour
      rw [rankSixGoodFrequency, hcard, selectedSixDirections_sum_eq, ← hV]
      exact ⟨he.le, Or.inr (of_decide_eq_true hs)⟩
  · right
    left
    obtain ⟨hrange, hq⟩ := Bool.and_eq_true_iff.mp htight
    have hge := (of_decide_eq_true hrange : 4 ≤ n ∧ n ≤ 7).1
    obtain ⟨q, hqV, hq⟩ := List.any_eq_true.mp hq
    obtain ⟨hr, hmatch⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨r, hrV, hr⟩ := List.any_eq_true.mp hr
    cases hfind : sixCensusFindMatching edge n (n - 4) (V.erase q) with
    | none => simp [hfind] at hmatch
    | some edges =>
      obtain ⟨e, he, hpair⟩ := sixCensusFindMatching_sound pair edge
        (fun _ _ h => of_decide_eq_true h) n (n - 4) (V.erase q) edges (hN.erase q) hfind
      have heV i := List.mem_of_mem_erase (he i)
      let f : Fin (n - 4) × Bool ↪ SixVector :=
        ⟨fun i => (e i).1, fun i j h => e.injective (rankSixSelectedLabels_injective
          (hm (e i) (heV i)) (hm (e j) (heV j)) h)⟩
      have hcount : (selectedSixDirections T u).card = 4 + (n - 4) := by
        rw [hcard]
        omega
      refine ⟨u, n - 4, f, hcount, fun i => hd (e i) (heV i), hpair,
        q.1, r.1, hd q hqV, hd r hrV, ?_, of_decide_eq_true hr⟩
      intro i hi
      have heq : e i = q := rankSixSelectedLabels_injective (hm (e i) (heV i)) (hm q hqV) hi
      exact hN.not_mem_erase (heq ▸ he i)

/-- Evaluate the requested frequencies in order until a witness is found. -/
def verifySixCensusFrequencies (pair : SixVector → SixVector → ZMod 2)
    (frequencies : List SixVector) (labels : List SixFibreLabel) : Bool :=
  frequencies.any (censusLeafFrequency pair labels)

theorem verifySixCensusFrequencies_sound (pair : SixVector → SixVector → ZMod 2)
    (frequencies : List SixVector) (labels : List SixFibreLabel) (hlabels : labels.Nodup)
    (h : verifySixCensusFrequencies pair frequencies labels = true) :
    RankSixLeafExclusion pair labels.toFinset := by
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp h
  exact censusLeafFrequency_sound pair labels hlabels u hu

end PauliTomography

#print axioms PauliTomography.verifySixCensusFrequencies_sound
