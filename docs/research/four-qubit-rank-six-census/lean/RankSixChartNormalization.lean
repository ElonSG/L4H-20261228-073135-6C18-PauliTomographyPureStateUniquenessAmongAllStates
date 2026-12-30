import RankSixFibreChart
import RankSixThreePairs

open Finset

set_option maxRecDepth 1024

namespace PauliTomography

/-- Translate all central bits by the same binary linear form. -/
def rankSixCentralShear (d : SixVector) : SixFibreLabel ≃ SixFibreLabel where
  toFun q := (q.1,q.2 + sixDot d q.1)
  invFun q := (q.1,q.2 - sixDot d q.1)
  left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)

def rankSixCoreOmissions : Finset SixFibreLabel :=
  univ.image fun i => (sixUnit i,0)

theorem rankSixCoreOmissions_card : rankSixCoreOmissions.card = 6 := by
  rw [rankSixCoreOmissions,card_image_of_injective _ (fun _ _ h => unit_injective (congrArg Prod.fst h))]
  simp

theorem rankSixCoreOmissions_zero_not_mem : ((0,0) : SixFibreLabel) ∉ rankSixCoreOmissions := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact unit_nonzero i (congrArg Prod.fst he)

private theorem rankSixCentralShear_zero (d : SixVector) (z : ZMod 2) :
    rankSixCentralShear d (0,z) = (0,z) := by
  simp [rankSixCentralShear,sixDot]

private theorem sixDot_left_add (u v x : SixVector) : sixDot (u + v) x = sixDot u x + sixDot v x := by
  simp [sixDot,add_mul,sum_add_distrib]

/-- A change of all six central basis bits merely translates the
frequency parameter. The active selected set itself is preserved. -/
theorem selectedSixDirections_normalized (T : Finset SixFibreLabel) (d u : SixVector) :
    selectedSixDirections (T.map (rankSixCentralShear d).toEmbedding) u =
      selectedSixDirections T (u-d) := by
  classical
  ext x
  simp only [selectedSixDirections,mem_image,mem_filter,mem_map]
  constructor
  · rintro ⟨p,⟨⟨q,hq,rfl⟩,hq0,hz⟩,rfl⟩
    refine ⟨q,⟨hq,hq0,?_⟩,rfl⟩
    change q.2 + sixDot d q.1 = sixDot u q.1 at hz
    have he := sixDot_left_add (u-d) d q.1
    rw [sub_add_cancel] at he
    exact add_right_cancel (hz.trans he)
  · rintro ⟨q,⟨hq,hq0,hz⟩,rfl⟩
    refine ⟨rankSixCentralShear d q,⟨⟨q,hq,rfl⟩,hq0,?_⟩,rfl⟩
    change q.2 + sixDot d q.1 = sixDot u q.1
    rw [hz,← sixDot_left_add,sub_add_cancel]

/-- Omitted measurements in the core chart are recovered by inverting
the central shear on every listed coordinate. -/
theorem rank_six_shear_labels_mem {S : Set (PauliLabel 4)}
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (d : SixVector) (q : SixFibreLabel) :
    q ∈ (rankSixChart B S).map (rankSixCentralShear d).toEmbedding ↔
      rankSixChartLabel B ((rankSixCentralShear d).symm q) ∉ S := by
  classical
  rw [← rankSixChart_mem]
  simp

theorem rank_six_shear_labels_pairing
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (d : SixVector) (p q : SixFibreLabel) :
    commutationPairing (rankSixChartLabel B ((rankSixCentralShear d).symm p))
      (rankSixChartLabel B ((rankSixCentralShear d).symm q)) =
      rankSixChartPairing B p.1 q.1 := by
  rw [rankSixChartLabel_pairing]
  rfl

/-- Six omitted basis directions can be placed in the zero-central-bit
section. The other seven labels consist of the omitted central axis
and six distinct additional noncentral labels. -/
theorem rank_six_chart_thirteen_normal_form {S : Set (PauliLabel 4)}
    (hR : (omittedCommutationMatrix S).rank = 6) (hC : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hI : (0 : PauliLabel 4) ∈ S) (hZ : threeActiveCentralLabel 0 1 ∉ S)
    (hNo : ¬ ∃ f : Fin 5 × Bool ↪ PauliLabel 4, (∀ i, f i ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ∃ (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (d : SixVector)
      (E : Finset SixFibreLabel),
      E.card = 6 ∧ (∀ q ∈ E, q.1 ≠ 0) ∧ Disjoint E rankSixCoreOmissions ∧
      (rankSixChart B S).map (rankSixCentralShear d).toEmbedding =
        insert (0,1) (rankSixCoreOmissions ∪ E) ∧
      (¬ ∃ f : Fin 5 × Bool ↪ SixFibreLabel,
        (∀ i, f i ∈ insert (0,1) (rankSixCoreOmissions ∪ E)) ∧
        ∀ i, rankSixChartPairing B (f (i,false)).1 (f (i,true)).1 ≠ 0) ∧
      ∀ u, selectedSixDirections (insert (0,1) (rankSixCoreOmissions ∪ E)) u =
        selectedSixDirections (rankSixChart B S) (u-d) := by
  classical
  obtain ⟨B,b,_,hB,_⟩ := exists_active_basis_for_rank_six hR hform
  let d : SixVector := fun i => rankSixCentralEquiv (b i)
  let σ := rankSixCentralShear d
  let T := (rankSixChart B S).map σ.toEmbedding
  have hT : T.card = 13 := by rw [card_map,rankSixChart_card B S hform,hC]
  have hCsub : rankSixCoreOmissions ⊆ T := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    apply Finset.mem_map.mpr
    refine ⟨(sixUnit i,d i), (rankSixChart_mem B S _).mpr ?_,?_⟩
    · rw [rankSixChartLabel_spec]
      have hBi : B.equivFun.symm (sixUnit i) = B i := by
        apply B.equivFun.injective
        rw [B.equivFun.apply_symm_apply]
        funext j
        simp [sixUnit,Pi.single_apply,eq_comm]
      rw [hBi]
      have hh : rankSixBit (d i) = b i := rankSixCentralEquiv.symm_apply_apply _
      rw [hh]
      exact hB i
    · change (sixUnit i,d i + sixDot d (sixUnit i)) = (sixUnit i,0)
      rw [dot_unit,(show ∀ x : ZMod 2, x + x = 0 by decide)]
  have hCentral (w : ZMod 2) : (0,w) ∈ T ↔ threeActiveCentralLabel 0 (rankSixBit w) ∉ S := by
    rw [← rankSixCentralShear_zero d w]
    have hMap (x : SixFibreLabel) : σ x ∈ T ↔ x ∈ rankSixChart B S := by
      exact mem_map' σ.toEmbedding
    rw [hMap,rankSixChart_mem,rankSixChartLabel_spec]
    simp only [map_zero]
    rfl
  have hZ' : ((0,1) : SixFibreLabel) ∈ T := (hCentral 1).mpr hZ
  have hI' : ((0,0) : SixFibreLabel) ∉ T := by
    intro h
    apply (hCentral 0).mp h
    rw [show threeActiveCentralLabel 0 (rankSixBit 0) = (0 : PauliLabel 4) by decide]
    exact hI
  let E := T \ insert (0,1) rankSixCoreOmissions
  have hZA : ((0,1) : SixFibreLabel) ∉ rankSixCoreOmissions := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact unit_nonzero i (congrArg Prod.fst he)
  have hBase := Finset.insert_subset hZ' hCsub
  have hEC : E.card = 6 := by
    rw [show E = T \ insert (0,1) rankSixCoreOmissions from rfl,card_sdiff_of_subset hBase,hT,
      card_insert_of_notMem hZA,rankSixCoreOmissions_card]
  have hE0 (q : SixFibreLabel) (hq : q ∈ E) : q.1 ≠ 0 := by
    intro h
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hq
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) q.2 with hz | hz
    · exact hI' ((Prod.ext h hz : q = (0,0)) ▸ ht)
    · exact hn (mem_insert.mpr (Or.inl (Prod.ext h hz)))
  have hDis : Disjoint E rankSixCoreOmissions := by
    rw [disjoint_left]
    exact fun _ he ha => (mem_sdiff.mp he).2 (mem_insert_of_mem ha)
  have hPart : T = insert (0,1) (rankSixCoreOmissions ∪ E) := by
    rw [← Finset.insert_union,Finset.union_sdiff_of_subset hBase]
  refine ⟨B,d,E,hEC,hE0,hDis,hPart,?_,?_⟩
  · rw [← hPart]
    rintro ⟨g,hg,hg'⟩
    let f : SixFibreLabel ↪ PauliLabel 4 :=
      σ.symm.toEmbedding.trans ⟨rankSixChartLabel B,rankSixChartLabel_injective B⟩
    exact hNo ⟨g.trans f,fun i => (rank_six_shear_labels_mem B d _).mp (hg i),
      fun i => by
        change commutationPairing (rankSixChartLabel B (σ.symm (g (i,false))))
          (rankSixChartLabel B (σ.symm (g (i,true)))) ≠ 0
        rw [rank_six_shear_labels_pairing]
        exact hg' i⟩
  · intro u
    rw [← hPart]
    exact selectedSixDirections_normalized (rankSixChart B S) d u

end PauliTomography

#print axioms PauliTomography.selectedSixDirections_normalized
#print axioms PauliTomography.rank_six_chart_thirteen_normal_form
