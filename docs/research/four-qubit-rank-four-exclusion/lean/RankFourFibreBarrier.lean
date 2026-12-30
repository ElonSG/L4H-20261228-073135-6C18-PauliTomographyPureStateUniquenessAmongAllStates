import RankFourThirteenOneNeighbour

open Matrix Finset

namespace PauliTomography

private def e₀ : ActiveFour := activeUnit 0
private def e₁ : ActiveFour := activeUnit 1
private def e₂ : ActiveFour := activeUnit 2
private def e₃ : ActiveFour := activeUnit 3
private def v : CentralTwo := Pi.single 0 1

private def barrierChart : Finset FibreLabel :=
  ((univ.erase 0 : Finset CentralTwo).image (fun w => (e₀,w))) ∪
  ((univ.erase 0 : Finset CentralTwo).image (fun w => (e₁,w))) ∪
  (univ.image (fun w => (e₂,w))) ∪
  {(e₀ + e₁,0),(e₃,0),(0,v)}

private def barrierPlane : Finset FibreLabel :=
  barrierChart.filter fun p => p.1 = e₀ ∨ p.1 = e₁ ∨ p.1 = e₀ + e₁

private def barrierLabels : Finset (PauliLabel 4) := barrierChart.image physicalFibreLabel

def rankFourBarrierRetained : Set (PauliLabel 4) :=
  {q | q ∉ barrierLabels}

private theorem barrier_label_mem (q : PauliLabel 4) :
    q ∈ omittedLabels rankFourBarrierRetained ↔ q ∈ barrierLabels := by
  classical
  rw [mem_omittedLabels]
  exact not_not

private theorem barrier_chart_mem (x : FibreLabel) :
    x ∈ physicalOmittedFibres rankFourBarrierRetained ↔ x ∈ barrierChart := by
  classical
  change (physicalFibreLabel x ∉ rankFourBarrierRetained) ↔ _
  rw [← mem_omittedLabels,barrier_label_mem,barrierLabels,Finset.mem_image]
  exact ⟨fun ⟨p,hp,he⟩ => (physicalFibreLabel_injective he) ▸ hp, fun hx => ⟨x,hx,rfl⟩⟩

theorem rank_four_barrier_card : (omittedLabels rankFourBarrierRetained).card = 13 := by
  classical
  rw [show omittedLabels rankFourBarrierRetained = barrierLabels from Finset.ext barrier_label_mem,
    barrierLabels,card_image_of_injective _ physicalFibreLabel_injective]
  decide

private theorem barrier_normal_form (q : PauliLabel 4) (hq : q ∉ rankFourBarrierRetained) :
    ∃ x, physicalFibreLabel x = q := by
  have hl := (barrier_label_mem q).mp (mem_omittedLabels.mpr hq)
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hl
  exact ⟨x,rfl⟩

theorem rank_four_barrier_spanning :
    Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres rankFourBarrierRetained)) = ⊤ := by
  classical
  let W := Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres rankFourBarrierRetained))
  have h (i : Fin 4) : activeLineBasis i ∈ W := by
    apply Submodule.subset_span
    refine ⟨(activeUnit i, if i.val < 2 then v else 0), (barrier_chart_mem _).mpr ?_, ?_⟩
    · fin_cases i <;> decide
    · simp
  apply top_unique
  rw [← activeLineBasis.span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

theorem rank_four_barrier_commutation_rank :
    (omittedCommutationMatrix rankFourBarrierRetained).rank = 4 := by
  classical
  let A := omittedCommutationMatrix rankFourBarrierRetained
  have hform (p : omittedLabels rankFourBarrierRetained) : ∃ q, physicalFibreLabel q = p.val :=
    barrier_normal_form _ (mem_omittedLabels.mp p.property)
  choose q hq using hform
  let L : Matrix (omittedLabels rankFourBarrierRetained) (Fin 4) (ZMod 2) :=
    fun p i => activePairing (q p).1 (activeUnit i)
  let R : Matrix (Fin 4) (omittedLabels rankFourBarrierRetained) (ZMod 2) :=
    fun i p => (q p).1 i
  have hA : A = L * R := by
    ext p r
    change commutationPairing p.val r.val = _
    rw [← hq p,← hq r,physicalFibreLabel_pairing,Matrix.mul_apply,Fin.sum_univ_four]
    simp [L,R,activePairing,activeUnit]
    ring
  have hUpper : A.rank ≤ 4 := hA ▸ (Matrix.rank_mul_le_left L R).trans
    (L.rank_le_card_width.trans (Fintype.card_fin 4).le)
  let x (i : Fin 4) : FibreLabel := (activeUnit i, if i.val < 2 then v else 0)
  have hx (i : Fin 4) : x i ∈ barrierChart := by fin_cases i <;> decide
  let f (i : Fin 4) : omittedLabels rankFourBarrierRetained :=
    ⟨physicalFibreLabel (x i),mem_omittedLabels.mpr ((barrier_chart_mem _).mpr (hx i))⟩
  let B : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun i j => activePairing (activeUnit i) (activeUnit j)
  have hB : A.submatrix f f = B := by
    ext i j
    exact physicalFibreLabel_pairing (x i) (x j)
  have hd : B.det ≠ 0 := by
    change (Matrix.of fun i j : Fin 4 => activePairing (activeUnit i) (activeUnit j)).det ≠ 0
    decide
  have hLower := (Matrix.rank_submatrix_le A f f)
  rw [hB,Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hLower
  exact Nat.le_antisymm hUpper hLower


theorem rank_four_barrier_unique_complete :
    ∃! x : ActiveFour, x ≠ 0 ∧ fibre (physicalOmittedFibres rankFourBarrierRetained) x = univ := by
  classical
  have h (x : ActiveFour) :
      fibre (physicalOmittedFibres rankFourBarrierRetained) x = univ ↔
        ∀ w : CentralTwo, (x,w) ∈ barrierChart := by
    simp only [Finset.eq_univ_iff_forall,mem_fibre,barrier_chart_mem]
  have hcheck : ∀ x : ActiveFour, (∀ w : CentralTwo, (x,w) ∈ barrierChart) ↔ x = e₂ := by decide
  refine ⟨e₂,⟨by decide, (h e₂).mpr ((hcheck e₂).mpr rfl)⟩,?_⟩
  exact fun x hx => (hcheck x).mp ((h x).mp hx.2)

theorem rank_four_barrier_no_compatible :
    ¬ ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo,
      CompatibleFibreSelection (fibre (physicalOmittedFibres rankFourBarrierRetained)) z := by
  classical
  rintro ⟨z,hz⟩
  have h₀ : z e₀ = 0 := by
    have h := hz e₀ (by decide)
    rcases h with h | h
    · have hh := (barrier_chart_mem (e₀,0)).mp (mem_fibre.mp (h ▸ mem_univ 0))
      exact (by decide : (e₀,0) ∉ barrierChart) hh |>.elim
    · by_contra hn
      apply h
      apply mem_fibre.mpr
      apply (barrier_chart_mem _).mpr
      exact (show ∀ w : CentralTwo, w ≠ 0 → (e₀,w) ∈ barrierChart by decide) _ hn
  have h₁ : z e₁ = 0 := by
    have h := hz e₁ (by decide)
    rcases h with h | h
    · have hh := (barrier_chart_mem (e₁,0)).mp (mem_fibre.mp (h ▸ mem_univ 0))
      exact (by decide : (e₁,0) ∉ barrierChart) hh |>.elim
    · by_contra hn
      apply h
      apply mem_fibre.mpr
      apply (barrier_chart_mem _).mpr
      exact (show ∀ w : CentralTwo, w ≠ 0 → (e₁,w) ∈ barrierChart by decide) _ hn
  have hzsum := hz (e₀+e₁) (by decide)
  rw [map_add,h₀,h₁,add_zero] at hzsum
  rcases hzsum with hzsum | hzsum
  · have hh := (barrier_chart_mem (e₀+e₁,v)).mp (mem_fibre.mp (hzsum ▸ mem_univ v))
    exact (by decide : (e₀+e₁,v) ∉ barrierChart) hh
  · exact hzsum (mem_fibre.mpr ((barrier_chart_mem _).mpr (by decide)))

private theorem pair_in_plane_or_star : ∀ p ∈ barrierChart, ∀ q ∈ barrierChart,
    activePairing p.1 q.1 ≠ 0 →
    (p ∈ barrierPlane ∧ q ∈ barrierPlane) ∨ p = (e₃,0) ∨ q = (e₃,0) := by decide

private theorem barrier_matching_upper
    (f : Fin 5 × Bool ↪ FibreLabel) (hf : ∀ i, f i ∈ barrierChart)
    (hp : ∀ i, activePairing (f (i,false)).1 (f (i,true)).1 ≠ 0) : False := by
  classical
  let I := univ.filter fun i : Fin 5 => f (i,false) ∈ barrierPlane ∧ f (i,true) ∈ barrierPlane
  let J := (univ : Finset (Fin 5)) \ I
  have hIJ : I.card + J.card = 5 := by
    rw [show J = univ \ I from rfl,card_sdiff_of_subset (Finset.subset_univ I),card_univ,Fintype.card_fin]
    have h := Finset.card_le_univ I
    rw [Fintype.card_fin] at h
    omega
  have hI : I.card ≤ 3 := by
    let P := (I ×ˢ (univ : Finset Bool)).map f
    have hsub : P ⊆ barrierPlane := by
      intro p hp'
      obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_map.mp hp'
      have hh := (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
      cases b
      · exact hh.1
      · exact hh.2
    have hle := Finset.card_le_card hsub
    rw [show P = (I ×ˢ (univ : Finset Bool)).map f from rfl,card_map,card_product,card_univ,
      Fintype.card_bool,show barrierPlane.card = 7 by decide] at hle
    omega
  have hJ : J.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hs (k : Fin 5) (hk : k ∈ J) : f (k,false) = (e₃,0) ∨ f (k,true) = (e₃,0) := by
      rcases pair_in_plane_or_star _ (hf _) _ (hf _) (hp k) with h | h
      · exact ((Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)).elim
      · exact h
    obtain ⟨u,hu⟩ : ∃ u : Bool, f (i,u) = (e₃,0) := (hs i hi).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨w,hw⟩ : ∃ w : Bool, f (j,w) = (e₃,0) := (hs j hj).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    exact congrArg Prod.fst (f.injective (hu.trans hw.symm))
  omega

private def barrierEdge (a : Fin 4 × Bool) : FibreLabel :=
  let c : CentralTwo := ![if a.1 = 2 then 0 else 1, if a.1 = 3 then 0 else 1]
  if a.1 = 0 then (if a.2 then e₃ else e₂,0)
  else (if a.2 then e₁ else e₀,c)

theorem rank_four_barrier_matching_four :
    FourFibrePairs (physicalOmittedFibres rankFourBarrierRetained) ∧
    ¬ ∃ f : Fin 5 × Bool ↪ FibreLabel, (∀ i, f i ∈ physicalOmittedFibres rankFourBarrierRetained) ∧
      ∀ i, activePairing (f (i,false)).1 (f (i,true)).1 ≠ 0 := by
  constructor
  · refine ⟨⟨barrierEdge,by decide⟩,fun i => (barrier_chart_mem _).mpr ?_,?_⟩
    · exact (show ∀ i, barrierEdge i ∈ barrierChart by decide) i
    · intro i
      exact (show ∀ i, activePairing (barrierEdge (i,false)).1 (barrierEdge (i,true)).1 ≠ 0 by decide) i
  · rintro ⟨f,hf,hp⟩
    exact barrier_matching_upper f (fun i => (barrier_chart_mem _).mp (hf i)) hp

theorem rank_four_barrier_uda (hUDP : pauliUDP rankFourBarrierRetained) :
    pauliUDA rankFourBarrierRetained := by
  classical
  have hlabel (x : FibreLabel) : physicalFibreLabel x ∉ rankFourBarrierRetained ↔ x ∈ barrierChart :=
    barrier_chart_mem x
  refine pauliUDA_of_thirteen_with_two_central_frequencies_and_singleton hUDP rank_four_barrier_card
    barrier_normal_form v v ?_ (activePauliLabel e₃) 0 ?_ ?_
  · intro w hw hv _
    apply Classical.byContradiction
    exact fun h => (show ∀ w : CentralTwo, w ≠ 0 → w ≠ v → (0,w) ∉ barrierChart by decide) w hw hv
      ((hlabel (0,w)).mp h)
  · exact (hlabel (e₃,0)).mpr (by decide)
  · intro w hw
    apply Classical.byContradiction
    exact fun h => (show ∀ w : CentralTwo, w ≠ 0 → (e₃,w) ∉ barrierChart by decide) w hw ((hlabel (e₃,w)).mp h)

end PauliTomography

#print axioms PauliTomography.rank_four_barrier_card
#print axioms PauliTomography.rank_four_barrier_spanning
#print axioms PauliTomography.rank_four_barrier_commutation_rank
#print axioms PauliTomography.rank_four_barrier_unique_complete
#print axioms PauliTomography.rank_four_barrier_no_compatible
#print axioms PauliTomography.rank_four_barrier_matching_four
#print axioms PauliTomography.rank_four_barrier_uda
