import RankSixFrequencyCases

open Finset

namespace PauliTomography

private theorem selectedFour_columns_card
    (V : Finset SixFibreLabel) (hV : V.card = 4) (hsum : ∑ x ∈ V, x.1 = 0)
    (i : Fin 6) (hu : ∃ x ∈ V, x.1 i = 1) :
    (V.filter (fun x => x.1 i = 1)).card = 2 ∨ (V.filter (fun x => x.1 i = 1)).card = 4 := by
  classical
  let D := V.filter (fun x => x.1 i = 1)
  have hDa : 0 < D.card := Finset.card_pos.mpr (by obtain ⟨x,hx,hi⟩ := hu; exact ⟨x,Finset.mem_filter.mpr ⟨hx,hi⟩⟩)
  have hDb : D.card ≤ 4 := (Finset.card_filter_le _ _).trans hV.le
  have h := congrFun hsum i
  rw [Finset.sum_apply] at h
  have he : (D.card : ZMod 2) = ∑ x ∈ V, x.1 i := by
    unfold D
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (x.1 i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hz : (D.card : ZMod 2) = 0 := he.trans h
  change D.card = 2 ∨ D.card = 4
  have hc : D.card = 1 ∨ D.card = 2 ∨ D.card = 3 ∨ D.card = 4 := by omega
  rcases hc with h1 | h2 | h3 | h4
  · rw [h1] at hz
    exact (by decide : (↑(1 : ℕ) : ZMod 2) ≠ 0) hz |>.elim
  · exact Or.inl h2
  · rw [h3] at hz
    exact (by decide : (↑(3 : ℕ) : ZMod 2) ≠ 0) hz |>.elim
  · exact Or.inr h4

private theorem quartets_no_good_flip_forces_shape
    (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i,base i) ∈ T)
    (hF : (rankSixExtras T base).card = 5)
    (hV : (rankSixSelectedLabels T (avoidRankSixCore base)).card = 4)
    (hsum : ∑ x ∈ rankSixSelectedLabels T (avoidRankSixCore base), x.1 = 0)
    (hbad : ¬ ∃ z, rankSixGoodFrequency T z) :
    ∃ (v : Fin 4 → SixFibreLabel) (y : SixFibreLabel),
      (∀ j, v j ∈ rankSixSelectedLabels T (avoidRankSixCore base)) ∧
      Function.Injective (Prod.fst ∘ v) ∧ (∑ j, (v j).1) = 0 ∧
      y ∈ rankSixExtras T base ∧ y ∉ rankSixSelectedLabels T (avoidRankSixCore base) ∧
      (quartetColumns (Prod.fst ∘ v)).card = 3 ∧
      (∀ i ∈ quartetColumns (Prod.fst ∘ v), y.1 i = 1) ∧
      (∀ i ∈ quartetColumns (Prod.fst ∘ v), ∃ j, (v j).1 = sixUnit i) ∧
      ∃ j, (v j).1 = y.1 := by
  classical
  let F := rankSixExtras T base
  let V := rankSixSelectedLabels T (avoidRankSixCore base)
  have hFV : V ⊆ F := rankSixSelected_at_baseline base
  have hFV1 : (F \ V).card = 1 := by rw [Finset.card_sdiff_of_subset hFV,hF,hV]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hFV1
  have hyF : y ∈ F := (Finset.mem_sdiff.mp (show y ∈ F \ V by rw [hy]; simp)).1
  have hyV : y ∉ V := (Finset.mem_sdiff.mp (show y ∈ F \ V by rw [hy]; simp)).2
  let e : Fin 4 ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hV])
  let v (j : Fin 4) := (e j).val
  let q := Prod.fst ∘ v
  have hv (j : Fin 4) : v j ∈ V := (e j).property
  have hinj : Function.Injective q := by
    intro i j hj
    exact e.injective (Subtype.ext (rankSixSelectedLabels_injective (hv i) (hv j) hj))
  have hq0 (j : Fin 4) : q j ≠ 0 := (rankSixSelectedLabels_mem.mp (hv j)).2.1
  have hq : (∑ j, q j) = 0 := by
    have hs := e.sum_comp (fun x : V => x.val.1)
    rw [Finset.sum_coe_sort] at hs
    exact hs.trans hsum
  have hstrong (i : Fin 6) (hi : i ∈ quartetColumns q) : y.1 i = 1 ∧ y.1 + sixUnit i ∈ quartetPairSums q := by
    let D := V.filter (fun x => x.1 i = 1)
    let K := V.filter (fun x => x.1 i = 0)
    let z := avoidRankSixCore base + sixUnit i
    have hcardD : D.card = 2 ∨ D.card = 4 := by
      apply selectedFour_columns_card V hV hsum i
      obtain ⟨j,hj⟩ := mem_quartetColumns.mp hi
      exact ⟨v j,hv j,hj⟩
    have hsplit : Disjoint K D := by
      refine Finset.disjoint_left.mpr (fun x hx hyD => ?_)
      exact zero_ne_one ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hyD).2)
    have hUnion : K ∪ D = V := by
      ext x
      rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        have h01 : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
        exact (h01 (x.1 i)).imp (fun he => ⟨h,he⟩) (fun he => ⟨h,he⟩)
    have hcardSum : K.card + D.card = 4 := by rw [← Finset.card_union_of_disjoint hsplit,hUnion,hV]
    have hsumK : (∑ x ∈ K, x.1) + (∑ x ∈ D, x.1) = 0 := by
      rw [← Finset.sum_union hsplit,hUnion,hsum]
    have hflip : rankSixSelectedLabels T z = insert (sixUnit i,base i)
        (K ∪ ({y} : Finset SixFibreLabel).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1)) := by
      have h := rankSixSelected_after_flip T base hbase i
      change rankSixSelectedLabels T z = insert (sixUnit i,base i)
        (K ∪ ((F \ V).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1))) at h
      rwa [hy] at h
    have hVnew : 4 ≤ (rankSixSelectedLabels T z).card := by
      by_contra! h
      apply hbad
      refine ⟨z,?_⟩
      unfold rankSixGoodFrequency
      rw [selectedSixDirections_card_eq]
      exact ⟨h.le,Or.inl h⟩
    have hK2 : K.card = 2 := by
      have hh := (Finset.card_insert_le (sixUnit i,base i)
        (K ∪ ({y} : Finset SixFibreLabel).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1)))
      rw [← hflip] at hh
      have hU := Finset.card_union_le K (({y} : Finset SixFibreLabel).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1))
      change (K ∪ ({y} : Finset SixFibreLabel).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1)).card ≤
        K.card + (({y} : Finset SixFibreLabel).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1)).card at hU
      have hyC := Finset.card_filter_le ({y} : Finset SixFibreLabel) (fun x => x.1 ≠ 0 ∧ x.1 i = 1)
      simp only [Finset.card_singleton] at hyC
      have hDge : 2 ≤ D.card := hcardD.elim (fun h => h.ge) (fun h => by omega)
      have hKle : K.card ≤ 2 := by omega
      have hKge : 2 ≤ K.card := by
        let N := ({y} : Finset SixFibreLabel).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1)
        have hUge : 3 ≤ (K ∪ N).card := by
          have h := hVnew.trans hh
          exact Nat.le_of_succ_le_succ h
        have ht : 3 ≤ K.card + N.card := hUge.trans hU
        have hn : N.card ≤ 1 := hyC
        omega
      omega
    have hy1 : y.1 ≠ 0 ∧ y.1 i = 1 := by
      by_contra h
      have hcut : rankSixSelectedLabels T z = insert (sixUnit i,base i) K := by
        rw [hflip,Finset.filter_singleton,ite_eq_right h,Finset.union_empty]
      have hlarge : 4 ≤ (insert (sixUnit i,base i) K).card := hcut ▸ hVnew
      have hfour := hlarge.trans (Finset.card_insert_le (sixUnit i,base i) K)
      rw [hK2] at hfour
      exact (by decide : ¬ (4 : ℕ) ≤ 3) hfour
    have hnew : rankSixSelectedLabels T z = insert (sixUnit i,base i) (insert y K) := by
      rw [hflip,Finset.filter_singleton,ite_eq_left hy1,Finset.union_singleton]
    have hIns : (sixUnit i,base i) ∉ insert y K := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact (Finset.mem_sdiff.mp hyF).2
          (h ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩))
      · exact core_label_not_in_selected T base i (Finset.mem_filter.mp h).1
    have hyK : y ∉ K := fun h => hyV (Finset.mem_filter.mp h).1
    have hnewCard : (rankSixSelectedLabels T z).card = 4 := by
      rw [hnew,Finset.card_insert_of_notMem hIns,Finset.card_insert_of_notMem hyK,hK2]
    have hzero : ∑ x ∈ rankSixSelectedLabels T z, x.1 = 0 := by
      by_contra hn
      apply hbad
      refine ⟨z,?_⟩
      unfold rankSixGoodFrequency
      rw [selectedSixDirections_card_eq,selectedSixDirections_sum_eq,hnewCard]
      exact ⟨le_rfl,Or.inr hn⟩
    rw [hnew,Finset.sum_insert hIns,Finset.sum_insert hyK] at hzero
    have hpair : y.1 + sixUnit i = ∑ x ∈ D, x.1 := by
      have h1 : (y.1 + sixUnit i) + (∑ x ∈ K, x.1) = 0 := by
        simpa only [add_assoc,add_comm,add_left_comm] using hzero
      have hcancel (x y : SixVector) (h : x + y = 0) : x = y := by
        funext i
        have h2 := congrFun h i
        exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ h2
      exact (hcancel _ _ h1).trans (hcancel _ _ hsumK)
    have hD : D.card = 2 := by omega
    obtain ⟨a,b,hab,hDab⟩ := Finset.card_eq_two.mp hD
    have haD : a ∈ D := by rw [hDab]; simp
    have hbD : b ∈ D := by rw [hDab]; simp
    have ha : a ∈ V := (Finset.mem_filter.mp haD).1
    have hb : b ∈ V := (Finset.mem_filter.mp hbD).1
    obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    obtain ⟨k,hk⟩ := e.surjective ⟨b,hb⟩
    have hja : v j = a := congrArg Subtype.val hj
    have hkb : v k = b := congrArg Subtype.val hk
    have hjk : j ≠ k := fun h => hab (hja.symm.trans (h ▸ hkb))
    rw [hDab,Finset.sum_pair hab,← hja,← hkb] at hpair
    refine ⟨hy1.2,?_⟩
    rw [hpair]
    exact six_quartet_pair_sum_mem q hq j k hjk
  obtain ⟨hu,hy'⟩ := six_quartet_shape_of_bad_flips q hinj hq0 hq y.1
    (fun i hi => (hstrong i hi).1) (fun i hi => (hstrong i hi).2)
  have hc := quartetColumns_card_eq_three q hinj hq0 y.1 (fun i hi => (hstrong i hi).2)
  exact ⟨v,y,hv,hinj,hq,hyF,hyV,hc,fun i hi => (hstrong i hi).1,hu,hy'⟩

def RankSixCompleteQuartet (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel) : Prop :=
    ∃ q : Fin 4 → SixVector, Function.Injective q ∧ (∀ i, q i ≠ 0) ∧
      (∑ i, q i) = 0 ∧ (∀ i j, B (q i) (q j) = 0) ∧ ∀ i z, (q i,z) ∈ T

/-- A chart with a central omission and no four pairs has a good
frequency, or it contains a complete commuting affine quartet. -/
theorem rank_six_good_frequency_or_complete_quartet
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel)
    (Bdiag : ∀ x, B x x = 0)
    (hcard : T.card = 12) (hC : ((0,1) : SixFibreLabel) ∈ T)
    (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i,base i) ∈ T)
    (e : Fin 3 × Bool ≃ Fin 6) (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (hNo : ¬ sixMatchingFour B T) : (∃ z, rankSixGoodFrequency T z) ∨ RankSixCompleteQuartet B T := by
  classical
  by_cases hb : ∃ z, rankSixGoodFrequency T z
  · exact Or.inl hb
  right
  obtain ⟨hV,hsum⟩ := rankSix_bad_baseline_exactly_four B T hcard hC base hbase e he hNo hb
  have hF := rankSixExtras_card T base hcard hC hbase
  obtain ⟨v,y,hv,huniq,hs,hyF,hyV,hI,hyOne,hu,hy⟩ := quartets_no_good_flip_forces_shape T base hbase hF hV hsum hb
  let q := Prod.fst ∘ v
  have hq0 (j : Fin 4) : q j ≠ 0 := (rankSixSelectedLabels_mem.mp (hv j)).2.1
  have hqT (j : Fin 4) : v j ∈ T := (rankSixSelectedLabels_mem.mp (hv j)).1
  have hqF (j : Fin 4) : v j ∈ rankSixExtras T base := rankSixSelected_at_baseline base (hv j)
  let I := quartetColumns q
  change I.card = 3 at hI
  have hyUnit (i : Fin 6) (hi : i ∈ I) : y.1 ≠ sixUnit i := by
    intro h
    obtain ⟨k,hk,hki⟩ : ∃ k ∈ I, k ≠ i := by
      by_contra! hh
      have hc : I.card ≤ 1 := Finset.card_le_one_iff.mpr (fun h1 h2 => (hh _ h1).trans (hh _ h2).symm)
      omega
    have hk' := congrFun h k
    rw [hyOne k hk,show sixUnit i k = 0 by simp [sixUnit,hki]] at hk'
    exact one_ne_zero hk'
  have hsubset : insert y.1 (I.image sixUnit) ⊆ (univ : Finset (Fin 4)).image q := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · obtain ⟨j,hj⟩ := hy
      exact Finset.mem_image.mpr ⟨j,mem_univ _,hj⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj⟩ := hu i hi
      exact Finset.mem_image.mpr ⟨j,mem_univ _,hj⟩
  have hcover : insert y.1 (I.image sixUnit) = (univ : Finset (Fin 4)).image q := by
    have hn : y.1 ∉ I.image sixUnit := by
      intro h
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      exact hyUnit i hi he.symm
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [Finset.card_image_of_injective _ huniq,Finset.card_univ,Fintype.card_fin,
      Finset.card_insert_of_notMem hn,Finset.card_image_of_injective _ unit_injective,hI]
  have hcomp_y (j : Fin 4) (hj : q j = y.1) (c : ZMod 2) : (q j,c) ∈ T := by
    have hne : (v j).2 ≠ y.2 := fun h => hyV (Prod.ext hj h ▸ hv j)
    have hbit : c = (v j).2 ∨ c = y.2 := (show ∀ a b c : ZMod 2, a ≠ b → c=a ∨ c=b by decide) _ _ _ hne
    rcases hbit with rfl | rfl
    · exact hqT j
    · rw [hj]
      exact (Finset.mem_sdiff.mp hyF).1
  refine ⟨q,huniq,hq0,hs,fun i j => rank_six_extras_commute B T base hbase e he hNo Bdiag
    (v i) (v j) (hqF i) (hqF j),?_⟩
  intro j c
  have hj : q j ∈ insert y.1 (I.image sixUnit) := hcover ▸ Finset.mem_image.mpr ⟨j,mem_univ _,rfl⟩
  rcases Finset.mem_insert.mp hj with hj | hj
  · exact hcomp_y j hj c
  · obtain ⟨i,_,hij⟩ := Finset.mem_image.mp hj
    have hn : (v j).2 ≠ base i := by
      intro h
      have hEq : v j = (sixUnit i,base i) := Prod.ext hij.symm h
      exact core_label_not_in_selected T base i (hEq ▸ hv j)
    rw [← hij]
    exact complete_twins_of_satellite base hbase i (v j) (hqT j) hij.symm hn c

end PauliTomography

#print axioms PauliTomography.rank_six_good_frequency_or_complete_quartet
