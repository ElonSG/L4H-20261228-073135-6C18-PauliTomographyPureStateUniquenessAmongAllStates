import RankSixFibreChart
import RankSixQuartetException

open Matrix Finset

namespace PauliTomography

private def sixDotLinear (z : SixVector) : SixVector →ₗ[ZMod 2] ZMod 2 where
  toFun x := sixDot z x
  map_add' x y := by simp [sixDot,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [sixDot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def physicalRankSixFrequency (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (z : SixVector) : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2 := (sixDotLinear z).comp B.equivFun.toLinearMap

noncomputable def rankSixActiveEquiv (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) :
    SixVector ≃ PauliLabel 3 := B.equivFun.symm.toEquiv.trans (frozenBinaryEquiv 3).symm

private theorem rankSixActiveEquiv_zero (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) :
    rankSixActiveEquiv B 0 = 0 := by
  apply (frozenBinaryEquiv 3).injective
  change frozenBinaryEquiv 3 ((frozenBinaryEquiv 3).symm (B.equivFun.symm 0)) = _
  rw [Equiv.apply_symm_apply,map_zero]
  rfl

private theorem rankSixFrequency_projected (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (z x : SixVector) : selectedCentralBit (physicalRankSixFrequency B z) (rankSixActiveEquiv B x) =
       rankSixBit (sixDot z x) := by
  have he : frozenBinaryEquiv 3 (rankSixActiveEquiv B x) = B.equivFun.symm x :=
    (frozenBinaryEquiv 3).apply_symm_apply _
  unfold selectedCentralBit physicalRankSixFrequency
  rw [he]
  change (if sixDot z (B.equivFun (B.equivFun.symm x)) = 0 then 0 else 1) = _
  rw [B.equivFun.apply_symm_apply]
  rfl

private theorem mem_rankSixSelectedDirection (T : Finset SixFibreLabel) (z x : SixVector) :
    x ∈ selectedSixDirections T z ↔ x ≠ 0 ∧ (x,sixDot z x) ∈ T := by
  classical
  unfold selectedSixDirections
  constructor
  · rintro hx
    obtain ⟨⟨p,c⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    have hh := Finset.mem_filter.mp hp
    exact ⟨hh.2.1,hh.2.2 ▸ hh.1⟩
  · rintro ⟨hn,hm⟩
    exact Finset.mem_image.mpr ⟨(x,sixDot z x),Finset.mem_filter.mpr ⟨hm,hn,rfl⟩,rfl⟩

private theorem mem_threeActiveFrequencySupport (S : Set (PauliLabel 4))
    (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2) (p : PauliLabel 3) :
    p ∈ threeActiveFrequencySupport S L ↔ p ≠ 0 ∧ threeActiveCentralLabel p (selectedCentralBit L p) ∉ S := by
  classical
  simp [threeActiveFrequencySupport]

private theorem finset_eq_image_of_equiv {α β : Type*} (e : α ≃ β) (s : Finset α) (t : Finset β)
    [DecidableEq β] (h : ∀ x, e x ∈ t ↔ x ∈ s) : t = s.image e := by
  ext b
  obtain ⟨x,rfl⟩ := e.surjective b
  rw [h,Finset.mem_image]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => e.injective he ▸ hy⟩

theorem physical_rank_six_frequency_support (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (S : Set (PauliLabel 4)) (z : SixVector) :
    threeActiveFrequencySupport S (physicalRankSixFrequency B z) =
      (selectedSixDirections (rankSixChart B S) z).image (rankSixActiveEquiv B) := by
  classical
  apply finset_eq_image_of_equiv
  intro x
  rw [mem_threeActiveFrequencySupport,rankSixFrequency_projected]
  have h0 : rankSixActiveEquiv B x ≠ 0 ↔ x ≠ 0 := by
    rw [← rankSixActiveEquiv_zero B]
    exact not_congr (rankSixActiveEquiv B).injective.eq_iff
  have hp : threeActiveCentralLabel (rankSixActiveEquiv B x) (rankSixBit (sixDot z x)) =
      rankSixChartLabel B (x,sixDot z x) := (rankSixChartLabel_spec B (x,sixDot z x)).symm
  rw [h0,hp,← rankSixChart_mem,← mem_rankSixSelectedDirection]

/-- An acceptable abstract frequency rules out a one-positive rank above
two in the physical four-qubit chart. -/
theorem physical_rank_six_good_frequency_excludes_kernel
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1) (hR : 2 < H.rank)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (z : SixVector) (hz : rankSixGoodFrequency (rankSixChart B S) z) : False := by
  classical
  let L := physicalRankSixFrequency B z
  let T := selectedSixDirections (rankSixChart B S) z
  let V := threeActiveFrequencySupport S L
  have hId : V = T.image (rankSixActiveEquiv B) := physical_rank_six_frequency_support B S z
  have hcard : V.card = T.card := by rw [hId,Finset.card_image_of_injective _ (rankSixActiveEquiv B).injective]
  obtain ⟨A,hA,htrace,hp,a,ha⟩ := three_active_frequency_aggregate hH hpos hR hform L
  let W := V.filter (fun p => a p ≠ 0)
  have hw : A = ∑ p ∈ W, (a p : ℂ) • pauliObservable p := by
    rw [ha]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun p hP hN => by
      have he : a p = 0 := by by_contra h; exact hN (Finset.mem_filter.mpr ⟨hP,h⟩)
      simp [he]) |>.symm
  have hC : W.card ≤ 4 := (Finset.card_filter_le _ _).trans (hcard.symm ▸ hz.1)
  have hnonzero (p : PauliLabel 3) (hp : p ∈ W) : a p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hI : (0 : PauliLabel 3) ∉ W := by
    intro h
    exact ((mem_threeActiveFrequencySupport S L 0).mp (Finset.mem_filter.mp h).1).1 rfl
  obtain ⟨hW,_,_,hSum⟩ := three_active_small_support_forces_affine_quartet W a hA hw htrace hp hC hI hnonzero
  have hWeq : W = V := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    rw [hW,hcard]
    exact hz.1)
  have hT4 : T.card = 4 := by rwa [hWeq,hcard] at hW
  have hTsum : (∑ v ∈ T, v) = 0 := by
    rw [hWeq,hId,Finset.sum_image (fun i _ j _ h => (rankSixActiveEquiv B).injective h)] at hSum
    have he (i : SixVector) : frozenBinaryEquiv 3 (rankSixActiveEquiv B i) = B.equivFun.symm i :=
      (frozenBinaryEquiv 3).apply_symm_apply _
    simp_rw [he] at hSum
    have hs : B.equivFun.symm (∑ v ∈ T, v) = 0 := by
      rw [map_sum]
      exact hSum
    exact B.equivFun.symm.injective (hs.trans B.equivFun.symm.map_zero.symm)
  rcases hz.2 with ht | ht
  · change T.card < 4 at ht
    omega
  · exact ht hTsum

end PauliTomography

#print axioms PauliTomography.physical_rank_six_good_frequency_excludes_kernel
