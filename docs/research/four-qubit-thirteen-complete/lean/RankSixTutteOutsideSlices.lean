import RankSixTutteTraversal

namespace PauliTomography

private theorem verifySixTutteChooseAcc_one {α β : Type}
    (add : α → β → β) (leaf : β → Bool) (seed : β) (xs : List α) :
    verifySixTutteChooseAcc add leaf 1 seed xs = xs.all (fun x => leaf (add x seed)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simpa only [verifySixTutteChooseAcc,Nat.not_lt_zero,ite_false,List.all_cons] using
      (congrArg (fun b => leaf (add x seed) && b) ih)

def verifySixTutteClassifiedAccOutsideRange {β : Type} (add : Fin 128 → β → β)
    (leaf : β → Bool) (seed : β) (k : Nat) (inSpace isOutside : Fin 128 → Bool)
    (first stop : Nat) : Bool :=
  let baseIn := (sixTuttePackedCore.filter inSpace).length
  let baseOut := (sixTuttePackedCore.filter isOutside).length
  let inside := sixTuttePackedCandidates.filter (fun q => !isOutside q && inSpace q)
  let middle := sixTuttePackedCandidates.filter (fun q => !isOutside q && !inSpace q)
  let outside := sixTuttePackedCandidates.filter (fun q => isOutside q && decide (first ≤ q.val ∧ q.val < stop))
  (List.range 2).all fun nOut =>
    (List.range (7-nOut)).all fun nIn =>
      if sixTutteRegionCountsOK k nIn nOut baseIn baseOut then
        if nOut = 0 ∧ ¬ (first = 0 ∧ 0 < stop) then true
        else verifySixTutteChooseAcc add (fun out =>
          verifySixTutteChooseAcc add (fun mid => verifySixTutteChooseAcc add leaf nIn mid inside)
            (6 - nOut - nIn) out middle)
          nOut seed outside
      else true

theorem verifySixTutteClassifiedAcc_of_outsideRanges {β : Type} (add : Fin 128 → β → β)
    (leaf : β → Bool) (seed : β) (k : Nat) (inSpace isOutside : Fin 128 → Bool)
    (parts : List (Nat × Nat))
    (hCovers : ∀ n : Fin 128, ∃ b ∈ parts, b.1 ≤ n.val ∧ n.val < b.2)
    (hCheck : ∀ b ∈ parts, verifySixTutteClassifiedAccOutsideRange add leaf seed k inSpace isOutside
      b.1 b.2 = true) : verifySixTutteClassifiedAcc add leaf seed k inSpace isOutside = true := by
  apply List.all_eq_true.mpr
  intro nOut hnOut
  have hOut := List.mem_range.mp hnOut
  apply List.all_eq_true.mpr
  intro nIn hnIn
  let coreIn := (sixTuttePackedCore.filter inSpace).length
  let coreOut := (sixTuttePackedCore.filter isOutside).length
  let inside := sixTuttePackedCandidates.filter (fun q => !isOutside q && inSpace q)
  let middle := sixTuttePackedCandidates.filter (fun q => !isOutside q && !inSpace q)
  let afterOut := fun out =>
    verifySixTutteChooseAcc add (fun mid => verifySixTutteChooseAcc add leaf nIn mid inside)
      (6-nOut-nIn) out middle
  let outside := sixTuttePackedCandidates.filter isOutside
  let outsideSlice (b : Nat × Nat) := sixTuttePackedCandidates.filter
    (fun q => isOutside q && decide (b.1 ≤ q.val ∧ q.val < b.2))
  change (if sixTutteRegionCountsOK k nIn nOut coreIn coreOut then
      verifySixTutteChooseAcc add afterOut nOut seed outside else true) = true
  by_cases hOK : sixTutteRegionCountsOK k nIn nOut coreIn coreOut = true
  · rw [ite_eq_left hOK]
    have hCheck' (b : Nat × Nat) (hb : b ∈ parts) :
        (if nOut = 0 ∧ ¬ (b.1 = 0 ∧ 0 < b.2) then true else
          verifySixTutteChooseAcc add afterOut nOut seed (outsideSlice b)) = true := by
      have h := List.all_eq_true.mp (hCheck b hb) nOut hnOut
      have h := List.all_eq_true.mp h nIn hnIn
      change (if sixTutteRegionCountsOK k nIn nOut coreIn coreOut then _ else true) = true at h
      rw [ite_eq_left hOK] at h
      exact h
    by_cases hn : nOut = 0
    · obtain ⟨b,hb,hlo,hhi⟩ := hCovers 0
      have hzero : b.1 = 0 := Nat.eq_zero_of_le_zero hlo
      have h := hCheck' b hb
      have hpos : 0 < b.2 := hhi
      have hnot : ¬ (nOut = 0 ∧ ¬ (b.1 = 0 ∧ 0 < b.2)) :=
        fun H => H.2 ⟨hzero,hpos⟩
      rw [ite_eq_right hnot,hn,verifySixTutteChooseAcc] at h
      simpa only [hn,verifySixTutteChooseAcc] using h
    · have hone : nOut = 1 := by omega
      rw [hone,verifySixTutteChooseAcc_one]
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨b,hb,hlo,hhi⟩ := hCovers q
      have h := hCheck' b hb
      rw [ite_eq_right (fun he => hn he.1),hone,verifySixTutteChooseAcc_one] at h
      apply List.all_eq_true.mp h
      obtain ⟨hm,hout⟩ := List.mem_filter.mp hq
      exact List.mem_filter.mpr ⟨hm, Bool.and_eq_true_iff.mpr ⟨hout,decide_eq_true ⟨hlo,hhi⟩⟩⟩
  · rw [ite_eq_right hOK]


theorem verifySixTutteClassifiedAccOutsideRange_full {β : Type} (add : Fin 128 → β → β)
    (leaf : β → Bool) (seed : β) (k : Nat) (inSpace isOutside : Fin 128 → Bool) :
    verifySixTutteClassifiedAccOutsideRange add leaf seed k inSpace isOutside 0 128 =
      verifySixTutteClassifiedAcc add leaf seed k inSpace isOutside := by
  have hFilter (q : Fin 128) : (isOutside q && decide (0 ≤ q.val ∧ q.val < 128)) = isOutside q := by
    simp [q.isLt]
  simp only [verifySixTutteClassifiedAccOutsideRange,verifySixTutteClassifiedAcc,hFilter]
  simp only [Nat.zero_lt_succ,true_and,not_true_eq_false,and_false,ite_false]

end PauliTomography

#print axioms PauliTomography.verifySixTutteClassifiedAcc_of_outsideRanges
