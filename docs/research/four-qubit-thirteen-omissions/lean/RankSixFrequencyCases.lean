import RankSixFlipSelection

open Finset

namespace PauliTomography

def rankSixGoodFrequency (T : Finset SixFibreLabel) (z : SixVector) : Prop :=
  (selectedSixDirections T z).card ≤ 4 ∧
    ((selectedSixDirections T z).card < 4 ∨ (∑ x ∈ selectedSixDirections T z, x) ≠ 0)

private theorem rankSixGoodFrequency_iff_selected (T : Finset SixFibreLabel) (z : SixVector) :
    rankSixGoodFrequency T z ↔
      (rankSixSelectedLabels T z).card ≤ 4 ∧
        ((rankSixSelectedLabels T z).card < 4 ∨ (∑ x ∈ rankSixSelectedLabels T z, x.1) ≠ 0) := by
  unfold rankSixGoodFrequency
  rw [selectedSixDirections_card_eq,selectedSixDirections_sum_eq]

private theorem sixSum_eval {s : Finset SixFibreLabel} (i : Fin 6) :
    (∑ x ∈ s, x.1) i = ∑ x ∈ s, x.1 i := by rw [Finset.sum_apply]

/-- If no acceptable frequency exists, the baseline necessarily selects
four nonzero directions whose total binary sum is zero. -/
theorem rankSix_bad_baseline_exactly_four
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel)
    (hcard : T.card = 12) (hC : ((0,1) : SixFibreLabel) ∈ T)
    (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i, base i) ∈ T)
    (e : Fin 3 × Bool ≃ Fin 6) (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (hNo : ¬sixMatchingFour B T) (hbad : ¬ ∃ z, rankSixGoodFrequency T z) :
    (rankSixSelectedLabels T (avoidRankSixCore base)).card = 4 ∧
      ∑ x ∈ rankSixSelectedLabels T (avoidRankSixCore base), x.1 = 0 := by
  classical
  let F := rankSixExtras T base
  let V := rankSixSelectedLabels T (avoidRankSixCore base)
  have hFV : V ⊆ F := rankSixSelected_at_baseline base
  have hF : F.card = 5 := rankSixExtras_card T base hcard hC hbase
  have hV : V.card ≤ 5 := (Finset.card_le_card hFV).trans hF.le
  have hb (z : SixVector) : ¬ rankSixGoodFrequency T z := fun h => hbad ⟨z,h⟩
  have hsmall : ¬V.card < 4 := fun h => hb (avoidRankSixCore base)
    ((rankSixGoodFrequency_iff_selected _ _).mpr ⟨h.le,Or.inl h⟩)
  by_cases hfive : V.card = 5
  · have hVF : V = F := Finset.eq_of_subset_of_card_le hFV (hF.le.trans_eq hfive.symm)
    let u : Fin 5 ≃ V := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hfive])
    let x (j : Fin 5) := (u j).val
    have hxV (j : Fin 5) : x j ∈ V := (u j).property
    have hxF (j : Fin 5) : x j ∈ F := hFV (hxV j)
    obtain ⟨i,j,k,hjk,hji,hki⟩ := (has_overlap_or_four_matching B T base hbase e he x
      (fun j => (Finset.mem_sdiff.mp (hxF j)).1)
      (fun j => (rankSixSelectedLabels_mem.mp (hxV j)).2.1)
      (fun j i h => (Finset.mem_sdiff.mp (hxF j)).2
        (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)))).resolve_right hNo
    let z := avoidRankSixCore base + sixUnit i
    let W := V.filter (fun q => q.1 i = 0)
    have hflip : rankSixSelectedLabels T z = insert (sixUnit i,base i) W := by
      have h := rankSixSelected_after_flip T base hbase i
      change rankSixSelectedLabels T z = insert (sixUnit i,base i) (W ∪
        ((F \ V).filter (fun x => x.1 ≠ 0 ∧ x.1 i = 1))) at h
      rwa [hVF.symm,Finset.sdiff_self,Finset.filter_empty,Finset.union_empty] at h
    have hd : x j ≠ x k := fun h => hjk (u.injective (Subtype.ext h))
    have hje : x j ∈ V.erase (x k) := Finset.mem_erase.mpr ⟨hd,hxV j⟩
    have hE : ((V.erase (x k)).erase (x j)).card = 3 := by
      rw [Finset.card_erase_of_mem hje,Finset.card_erase_of_mem (hxV k),hfive]
    have hW : W ⊆ (V.erase (x k)).erase (x j) := by
      intro v hv
      obtain ⟨hvV,h0⟩ := Finset.mem_filter.mp hv
      have h1 : v ≠ x j := fun h => by rw [h,hji] at h0; exact one_ne_zero h0
      have h2 : v ≠ x k := fun h => by rw [h,hki] at h0; exact one_ne_zero h0
      exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2,hvV⟩⟩
    have hW' : W.card ≤ 3 := (Finset.card_le_card hW).trans hE.le
    have hIns : (sixUnit i,base i) ∉ W := fun h => core_label_not_in_selected T base i (Finset.mem_filter.mp h).1
    have hsum : (∑ q ∈ rankSixSelectedLabels T z, q.1) ≠ 0 := by
      intro h
      have hz := congrFun h i
      rw [hflip,Finset.sum_insert hIns,Pi.add_apply,sixSum_eval] at hz
      have hzero : ∑ q ∈ W, q.1 i = 0 := Finset.sum_eq_zero (fun q hq => (Finset.mem_filter.mp hq).2)
      rw [hzero,add_zero] at hz
      simp [sixUnit] at hz
    have hcardZ : (rankSixSelectedLabels T z).card ≤ 4 := by
      rw [hflip,Finset.card_insert_of_notMem hIns]
      omega
    exact (hb z ((rankSixGoodFrequency_iff_selected _ _).mpr ⟨hcardZ,Or.inr hsum⟩)).elim
  · have hV4 : V.card = 4 := by omega
    refine ⟨hV4,?_⟩
    by_contra h
    exact hb (avoidRankSixCore base) ((rankSixGoodFrequency_iff_selected _ _).mpr ⟨hV4.le,Or.inr h⟩)

private theorem rank_six_core_matching_extend
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2)
    (hbase : ∀ i, (sixUnit i,base i) ∈ T) (e : Fin 3 × Bool ≃ Fin 6)
    (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (x y : SixFibreLabel) (hx : x ∈ rankSixExtras T base) (hy : y ∈ rankSixExtras T base)
    (hxy : B x.1 y.1 ≠ 0) (hne : x ≠ y) : sixMatchingFour B T := by
  classical
  let f (z : Fin 4 × Bool) : SixFibreLabel :=
    Fin.cases (if z.2 then y else x) (fun i => (sixUnit (e (i,z.2)),base (e (i,z.2)))) z.1
  have hN {z : SixFibreLabel} (hz : z ∈ rankSixExtras T base) (i : Fin 6) :
      (sixUnit i,base i) ≠ z := fun h => (Finset.mem_sdiff.mp hz).2
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  have hf : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hh
        cases a <;> cases b
        · rfl
        · exact (hne hh).elim
        · exact (hne hh.symm).elim
        · rfl
      · intro hh
        cases a
        · exact ((hN hx _) hh.symm).elim
        · exact ((hN hy _) hh.symm).elim
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hh
        cases b
        · exact ((hN hx _) hh).elim
        · exact ((hN hy _) hh).elim
      · intro hh
        have h' : (i,a) = (j,b) := e.injective (unit_injective (congrArg Prod.fst hh))
        exact congrArg (fun z : Fin 3 × Bool => (z.1.succ,z.2)) h'
  refine ⟨⟨f,hf⟩,?_,?_⟩
  · rintro ⟨i,b⟩
    refine Fin.cases ?_ (fun j => hbase (e (j,b))) i
    cases b
    · exact (Finset.mem_sdiff.mp hx).1
    · exact (Finset.mem_sdiff.mp hy).1
  · intro i
    refine Fin.cases hxy he i

theorem rank_six_extras_commute
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel) (base : Fin 6 → ZMod 2)
    (hbase : ∀ i, (sixUnit i,base i) ∈ T) (e : Fin 3 × Bool ≃ Fin 6)
    (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (hNo : ¬sixMatchingFour B T) (Bdiag : ∀ x, B x x = 0)
    (x y : SixFibreLabel) (hx : x ∈ rankSixExtras T base) (hy : y ∈ rankSixExtras T base) : B x.1 y.1 = 0 := by
  by_contra hn
  have hne : x ≠ y := fun h => hn (h ▸ Bdiag x.1)
  exact hNo (rank_six_core_matching_extend B T base hbase e he x y hx hy hn hne)

end PauliTomography

#print axioms PauliTomography.rankSix_bad_baseline_exactly_four
#print axioms PauliTomography.rank_six_extras_commute
