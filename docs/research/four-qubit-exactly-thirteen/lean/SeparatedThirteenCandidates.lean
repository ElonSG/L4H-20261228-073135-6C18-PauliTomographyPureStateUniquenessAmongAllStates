import ThreeActiveTensorExclusion

open Matrix Finset

namespace PauliTomography

private def firstOmissionsCommon : List (PauliLabel 3 × Fin 2) :=
  [(![0,0,0],1), (![1,0,0],0), (![1,0,0],1), (![0,1,0],0), (![0,1,0],1),
   (![1,1,0],0), (![1,1,0],1), (![0,0,1],0), (![0,0,1],1), (![0,0,3],0),
   (![0,3,0],0), (![3,0,0],0)]

/-- The first two masks from the rank-six four-matching screen differ
only in whether IIZZ or IZIZ is omitted. -/
def firstSeparatedThirteen (alternate : Bool) : Set (PauliLabel 4) :=
  fun q => ¬ ∃ x ∈ ((if alternate then (![0,3,0],1) else (![0,0,3],1)) :: firstOmissionsCommon),
    threeActiveCentralLabel x.1 x.2 = q

private theorem card_of_omitted_chart (L : List (PauliLabel 3 × Fin 2))
    (hL : L.toFinset.card = 13) :
    (omittedLabels (fun q => ¬ ∃ x ∈ L, threeActiveCentralLabel x.1 x.2 = q)).card = 13 := by
  classical
  let f : PauliLabel 3 × Fin 2 ↪ PauliLabel 4 :=
    ⟨fun x => threeActiveCentralLabel x.1 x.2, threeActiveCentralLabel_injective⟩
  have heq : omittedLabels (fun q => ¬ ∃ x ∈ L, threeActiveCentralLabel x.1 x.2 = q) =
      L.toFinset.map f := by
    ext q
    rw [@mem_omittedLabels 4 (fun q => ¬ ∃ x ∈ L, threeActiveCentralLabel x.1 x.2 = q) q,
      Finset.mem_map]
    constructor
    · intro h
      obtain ⟨x, hx, he⟩ := not_not.mp h
      exact ⟨x, List.mem_toFinset.mpr hx, he⟩
    · rintro ⟨x, hx, he⟩
      exact not_not.mpr ⟨x, List.mem_toFinset.mp hx, he⟩
  rw [heq, Finset.card_map, hL]

theorem first_separated_thirteen_card (alternate : Bool) :
    (omittedLabels (firstSeparatedThirteen alternate)).card = 13 := by
  unfold firstSeparatedThirteen
  apply card_of_omitted_chart
  cases alternate <;> decide

private theorem first_labels_local (alternate : Bool)
    (x : PauliLabel 3 × Fin 2)
    (hx : x ∈ ((if alternate then (![0,3,0],1) else (![0,0,3],1)) :: firstOmissionsCommon)) :
    (∃ u : PauliLabel 2, x.1 = Fin.append u (0 : PauliLabel 1)) ∨
      (∃ v : PauliLabel 1, x.1 = Fin.append 0 v) := by
  cases alternate <;> simp only [Bool.false_eq_true,ite_false,ite_true,firstOmissionsCommon,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  all_goals
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst x <;> decide

/-- Both displayed thirteen-omission sets satisfy UDA whenever they
satisfy UDP. -/
theorem first_separated_thirteen_uda (alternate : Bool)
    (hUDP : pauliUDP (firstSeparatedThirteen alternate)) :
    pauliUDA (firstSeparatedThirteen alternate) := by
  classical
  refine pauliUDA_of_separated_three_active_support hUDP ?_ 0 ?_
  · intro q hq
    change ¬ ¬ ∃ x : PauliLabel 3 × Fin 2, x ∈ _ ∧ threeActiveCentralLabel x.1 x.2 = q at hq
    obtain ⟨x,_,he⟩ := not_not.mp hq
    exact ⟨x.1,x.2,he⟩
  · intro p hp
    let b := selectedCentralBit (0 : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2) p
    have hq : threeActiveCentralLabel p b ∉ firstSeparatedThirteen alternate :=
      ((Finset.mem_filter.mp hp).2).2
    change ¬ ¬ ∃ x : PauliLabel 3 × Fin 2,
      x ∈ _ ∧ threeActiveCentralLabel x.1 x.2 = threeActiveCentralLabel p b at hq
    obtain ⟨x,hx,he⟩ := not_not.mp hq
    have hx' : x = (p,b) := threeActiveCentralLabel_injective he
    subst x
    exact first_labels_local alternate (p,b) hx

private def thirdOmissions : List (PauliLabel 3 × Fin 2) :=
  (![0,3,3],0) :: firstOmissionsCommon

/-- The third mask uses IZZI in place of the extra central-twisted
factor in the first two masks. -/
def thirdSeparatedThirteen : Set (PauliLabel 4) :=
  fun q => ¬ ∃ x ∈ thirdOmissions, threeActiveCentralLabel x.1 x.2 = q

theorem third_separated_thirteen_card :
    (omittedLabels thirdSeparatedThirteen).card = 13 := by
  unfold thirdSeparatedThirteen
  exact card_of_omitted_chart thirdOmissions (by decide)

private def thirdPhase : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2 where
  toFun x := (x 2).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A frequency discards the interacting direction of the third mask. -/
theorem third_separated_thirteen_uda (hUDP : pauliUDP thirdSeparatedThirteen) :
    pauliUDA thirdSeparatedThirteen := by
  classical
  refine pauliUDA_of_separated_three_active_support hUDP ?_ thirdPhase ?_
  · intro q hq
    change ¬ ¬ ∃ x : PauliLabel 3 × Fin 2, x ∈ thirdOmissions ∧
      threeActiveCentralLabel x.1 x.2 = q at hq
    obtain ⟨x,_,he⟩ := not_not.mp hq
    exact ⟨x.1,x.2,he⟩
  · intro p hp
    let b := selectedCentralBit thirdPhase p
    have hq : threeActiveCentralLabel p b ∉ thirdSeparatedThirteen :=
      ((Finset.mem_filter.mp hp).2).2
    change ¬ ¬ ∃ x : PauliLabel 3 × Fin 2, x ∈ thirdOmissions ∧
      threeActiveCentralLabel x.1 x.2 = threeActiveCentralLabel p b at hq
    obtain ⟨x,hx,he⟩ := not_not.mp hq
    have hx' : x = (p,b) := threeActiveCentralLabel_injective he
    subst x
    rcases List.mem_cons.mp hx with h | h
    · have hP : p = ![0,3,3] := congrArg (fun x : PauliLabel 3 × Fin 2 => x.1) h
      have hB : b = 0 := congrArg (fun x : PauliLabel 3 × Fin 2 => x.2) h
      have hn : selectedCentralBit thirdPhase ![0,3,3] ≠ 0 := by decide
      exact (hn (hP ▸ hB)).elim
    · exact first_labels_local false (p,b) (List.mem_cons.mpr (Or.inr h))

end PauliTomography

#print axioms PauliTomography.first_separated_thirteen_uda
#print axioms PauliTomography.third_separated_thirteen_uda
#print axioms PauliTomography.first_separated_thirteen_card
#print axioms PauliTomography.third_separated_thirteen_card
