import SixDirectionQuartet

open Finset

namespace PauliTomography

noncomputable def rankSixSelectedLabels (T : Finset SixFibreLabel) (z : SixVector) : Finset SixFibreLabel := by
  classical
  exact T.filter (fun x => x.1 ≠ 0 ∧ x.2 = sixDot z x.1)

theorem rankSixSelectedLabels_mem {T : Finset SixFibreLabel} {z : SixVector} {x : SixFibreLabel} :
    x ∈ rankSixSelectedLabels T z ↔ x ∈ T ∧ x.1 ≠ 0 ∧ x.2 = sixDot z x.1 := by
  classical
  simp [rankSixSelectedLabels]

theorem rankSixSelectedLabels_injective {T : Finset SixFibreLabel} {z : SixVector} :
    Set.InjOn Prod.fst (rankSixSelectedLabels T z : Set SixFibreLabel) := by
  intro x hx y hy h
  have hx' := (rankSixSelectedLabels_mem.mp hx).2.2
  have hy' := (rankSixSelectedLabels_mem.mp hy).2.2
  exact Prod.ext h (hx'.trans ((congrArg (sixDot z) h).trans hy'.symm))

@[simp] theorem selectedSixDirections_card_eq (T : Finset SixFibreLabel) (z : SixVector) :
    (selectedSixDirections T z).card = (rankSixSelectedLabels T z).card := by
  classical
  unfold selectedSixDirections
  exact Finset.card_image_of_injOn rankSixSelectedLabels_injective

theorem selectedSixDirections_sum_eq (T : Finset SixFibreLabel) (z : SixVector) :
    ∑ v ∈ selectedSixDirections T z, v = ∑ x ∈ rankSixSelectedLabels T z, x.1 := by
  classical
  unfold selectedSixDirections
  exact Finset.sum_image (fun _ ha _ hb h => rankSixSelectedLabels_injective ha hb h)

noncomputable def rankSixCore (base : Fin 6 → ZMod 2) : Finset SixFibreLabel :=
  univ.image (fun i => (sixUnit i,base i))

noncomputable def rankSixExtras (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2) : Finset SixFibreLabel :=
  T \ insert (0,1) (rankSixCore base)

private theorem rankSixCore_card (base : Fin 6 → ZMod 2) : (rankSixCore base).card = 6 := by
  classical
  unfold rankSixCore
  rw [Finset.card_image_of_injective _ (fun _ _ h => unit_injective (congrArg Prod.fst h)),Finset.card_univ,Fintype.card_fin]

private theorem centre_not_core (base : Fin 6 → ZMod 2) : ((0,1) : SixFibreLabel) ∉ rankSixCore base := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact unit_nonzero i (congrArg Prod.fst hi)

theorem rankSixExtras_card (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2)
    (hcard : T.card = 12) (hC : ((0,1) : SixFibreLabel) ∈ T)
    (hbase : ∀ i, (sixUnit i,base i) ∈ T) : (rankSixExtras T base).card = 5 := by
  classical
  have hCT : insert ((0,1) : SixFibreLabel) (rankSixCore base) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hC
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hbase i
  unfold rankSixExtras
  rw [Finset.card_sdiff_of_subset hCT,Finset.card_insert_of_notMem (centre_not_core base),rankSixCore_card,hcard]

def avoidRankSixCore (base : Fin 6 → ZMod 2) : SixVector := fun i => base i+1

private theorem modTwo_ne_add_one (b : ZMod 2) : b ≠ b+1 := by
  exact (show ∀ b : ZMod 2, b ≠ b+1 by decide) b

private theorem modTwo_not_same_toggles (a b : ZMod 2) : a ≠ b ↔ a = b+1 := by
  exact (show ∀ a b : ZMod 2, a ≠ b ↔ a = b+1 by decide) a b

theorem rankSixSelected_at_baseline {T : Finset SixFibreLabel} (base : Fin 6 → ZMod 2) :
    rankSixSelectedLabels T (avoidRankSixCore base) ⊆ rankSixExtras T base := by
  classical
  intro x hx
  obtain ⟨ht,hz,he⟩ := rankSixSelectedLabels_mem.mp hx
  refine Finset.mem_sdiff.mpr ⟨ht,fun hn => ?_⟩
  rcases Finset.mem_insert.mp hn with rfl | hn
  · exact hz rfl
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    rw [dot_unit] at he
    exact modTwo_ne_add_one _ he

private theorem rankSixCore_disjoint_extras (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2) (i : Fin 6) :
    (sixUnit i,base i) ∉ rankSixExtras T base := by
  intro h
  apply (Finset.mem_sdiff.mp h).2
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem rankSixSelected_after_flip (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2)
    (hbase : ∀ i, (sixUnit i,base i) ∈ T) (i : Fin 6) :
    let u := avoidRankSixCore base
    let F := rankSixExtras T base
    let V := rankSixSelectedLabels T u
    rankSixSelectedLabels T (u + sixUnit i) =
      insert (sixUnit i,base i) ((V.filter (fun x => x.1 i = 0)) ∪
        ((F \ V).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1))) := by
  classical
  let u := avoidRankSixCore base
  let F := rankSixExtras T base
  let V := rankSixSelectedLabels T u
  change rankSixSelectedLabels T (u + sixUnit i) =
     insert (sixUnit i,base i) ((V.filter (fun x => x.1 i = 0)) ∪
       ((F \ V).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1)))
  have hb (j : Fin 6) : base j = sixDot (u + sixUnit i) (sixUnit j) ↔ j = i := by
    rw [dot_flip,dot_unit]
    by_cases h : j = i
    · subst j
      simp [sixUnit,u,avoidRankSixCore,add_assoc,show (1 : ZMod 2)+1=0 by decide]
    · simp [sixUnit,Ne.symm h,h,u,avoidRankSixCore]
  ext x
  rw [rankSixSelectedLabels_mem,Finset.mem_insert,Finset.mem_union,Finset.mem_filter,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨hT,hz,he⟩
    by_cases hx : x ∈ F
    · right
      have hb0 := (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (x.1 i)
      rcases hb0 with h | h
      · left
        rw [dot_flip,h,add_zero] at he
        exact ⟨rankSixSelectedLabels_mem.mpr ⟨hT,hz,he⟩,h⟩
      · right
        rw [dot_flip,h] at he
        refine ⟨⟨hx,?_⟩,hz,h⟩
        intro hV
        exact modTwo_ne_add_one _ ((rankSixSelectedLabels_mem.mp hV).2.2.symm.trans he)
    · left
      have hcase : x ∈ insert ((0,1) : SixFibreLabel) (rankSixCore base) := by
        by_contra hn
        exact hx (Finset.mem_sdiff.mpr ⟨hT,hn⟩)
      rcases Finset.mem_insert.mp hcase with rfl | hcore
      · exact (hz rfl).elim
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hcore
        rw [(hb j).mp he]
  · rintro (rfl | ⟨hx,h0⟩ | ⟨⟨hx,hnot⟩,hz,h1⟩)
    · exact ⟨hbase i,unit_nonzero i,(hb i).mpr rfl⟩
    · obtain ⟨hT,hz,he⟩ := rankSixSelectedLabels_mem.mp hx
      exact ⟨hT,hz,by rw [dot_flip,h0,add_zero,he]⟩
    · have hT := (Finset.mem_sdiff.mp hx).1
      have hne : x.2 ≠ sixDot u x.1 := fun h => hnot (rankSixSelectedLabels_mem.mpr ⟨hT,hz,h⟩)
      exact ⟨hT,hz,by rw [dot_flip,h1]; exact (modTwo_not_same_toggles _ _).mp hne⟩

theorem core_label_not_in_selected (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2) (i : Fin 6) :
    (sixUnit i,base i) ∉ rankSixSelectedLabels T (avoidRankSixCore base) :=
  fun h => rankSixCore_disjoint_extras T base i (rankSixSelected_at_baseline base h)

end PauliTomography

#print axioms PauliTomography.rankSixSelected_after_flip
