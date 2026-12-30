import RankSixTutteOrbitSearch
import RankSixTutteOutsideSlices

namespace PauliTomography

/-- An independently checkable slice of one chart/rank. A support
mask selects the region, and a label code selects the only possible
outside extra. The zero code selects completions without one. -/
structure RankSixOrbitSlice where
  maskFirst : Nat
  maskStop : Nat
  labelFirst : Nat
  labelStop : Nat

def verifyRankSixTutteOrbitSliceAcc {β : Type}
    (add : Fin 128 → β → β) (leaf : β → Bool) (seed : β)
    (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size) (part : RankSixOrbitSlice) : Bool :=
  (rankSixTutteShapes k).all fun t =>
    if part.maskFirst ≤ t.1.val ∧ t.1.val < part.maskStop then
      if (verifyRankSixTutteOrbitDescent k r t.1 t.2).isSome then true
      else
        let inside := rankSixTutteShapeInside r t.1 t.2
        let outside := rankSixTutteShapeOutside t.1 t.2
        if (List.finRange 128).all (fun q => !(inside q && outside q)) then
          verifySixTutteClassifiedAccOutsideRange add leaf seed k inside outside part.labelFirst part.labelStop
        else true
    else true

theorem verifyRankSixTutteOrbitShape_of_slices {β : Type}
    (add : Fin 128 → β → β) (leaf : β → Bool) (seed : β)
    (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size)
    (parts : List RankSixOrbitSlice)
    (hCover : ∀ m : Fin 64, ∀ q : Fin 128, ∃ p ∈ parts,
      p.maskFirst ≤ m.val ∧ m.val < p.maskStop ∧ p.labelFirst ≤ q.val ∧ q.val < p.labelStop)
    (hCheck : ∀ p ∈ parts, verifyRankSixTutteOrbitSliceAcc add leaf seed k r p = true)
    (m n : Fin 64) (hShape : (m,n) ∈ rankSixTutteShapes k) :
    verifyRankSixTutteOrbitShapeAcc add leaf seed k r m n = true := by
  unfold verifyRankSixTutteOrbitShapeAcc
  split
  · rfl
  · next hDesc =>
    let inside := rankSixTutteShapeInside r m n
    let outside := rankSixTutteShapeOutside m n
    change (if (List.finRange 128).all fun q => !(inside q && outside q) then
      verifySixTutteClassifiedAcc add leaf seed k inside outside else true) = true
    split
    · next hIso =>
      let goodParts := parts.filter fun p => decide (p.maskFirst ≤ m.val ∧ m.val < p.maskStop)
      let labels := goodParts.map fun part => (part.labelFirst,part.labelStop)
      have hLabels (q : Fin 128) : ∃ b ∈ labels, b.1 ≤ q.val ∧ q.val < b.2 := by
        obtain ⟨p,hp,hm0,hm1,hq0,hq1⟩ := hCover m q
        exact ⟨(p.labelFirst,p.labelStop),List.mem_map.mpr
          ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true ⟨hm0,hm1⟩⟩,rfl⟩,hq0,hq1⟩
      apply verifySixTutteClassifiedAcc_of_outsideRanges add leaf seed k inside outside labels hLabels
      intro b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hm,hfilter⟩ := List.mem_filter.mp hp
      have h := List.all_eq_true.mp (hCheck p hm) (m,n) hShape
      have hs : p.maskFirst ≤ m.val ∧ m.val < p.maskStop := of_decide_eq_true hfilter
      change (if p.maskFirst ≤ m.val ∧ m.val < p.maskStop then
        if (verifyRankSixTutteOrbitDescent k r m n).isSome then true
        else if (List.finRange 128).all (fun q => !(inside q && outside q)) then
          verifySixTutteClassifiedAccOutsideRange add leaf seed k inside outside p.labelFirst p.labelStop
        else true else true) = true at h
      rw [ite_eq_left hs,ite_eq_right hDesc,ite_eq_left hIso] at h
      exact h
    · rfl

/-- Check that a supplied rectangle partition covers the fixed
six-bit masks and seven-bit outside labels. -/
def verifyRankSixTutteOrbitSlicesCover (parts : List RankSixOrbitSlice) : Bool :=
  (List.finRange 64).all fun m =>
    (List.finRange 128).all fun q =>
      parts.any fun p => decide (p.maskFirst ≤ m.val ∧ m.val < p.maskStop ∧
        p.labelFirst ≤ q.val ∧ q.val < p.labelStop)

theorem verifyRankSixTutteOrbitSlicesCover_sound (parts : List RankSixOrbitSlice)
    (h : verifyRankSixTutteOrbitSlicesCover parts = true)
    (m : Fin 64) (q : Fin 128) :
    ∃ p ∈ parts, p.maskFirst ≤ m.val ∧ m.val < p.maskStop ∧ p.labelFirst ≤ q.val ∧ q.val < p.labelStop := by
  have he := List.all_eq_true.mp h m (by simp)
  have he := List.all_eq_true.mp he q (by simp)
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp he
  exact ⟨p,hp,of_decide_eq_true he⟩


theorem verifyRankSixTutteOrbitSliceAcc_full {β : Type}
    (add : Fin 128 → β → β) (leaf : β → Bool) (seed : β)
    (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size) (start stop : Nat) :
    verifyRankSixTutteOrbitSliceAcc add leaf seed k r ⟨start,stop,0,128⟩ =
      verifyRankSixTutteOrbitGraphRangeAcc add leaf seed k r start stop := by
  simp only [verifyRankSixTutteOrbitSliceAcc,verifyRankSixTutteOrbitGraphRangeAcc,
    verifyRankSixTutteOrbitShapeAcc,verifySixTutteClassifiedAccOutsideRange_full]

end PauliTomography

#print axioms PauliTomography.verifyRankSixTutteOrbitShape_of_slices
