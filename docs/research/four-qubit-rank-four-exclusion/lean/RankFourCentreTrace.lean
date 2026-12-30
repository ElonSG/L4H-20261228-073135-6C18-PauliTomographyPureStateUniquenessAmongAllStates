import RankFourUniqueComplete
import RankSixThreePairs
import RankFourOneNeighbourTrace

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem block_trace_formula (b : PauliLabel 2 → CentralTwo → ℝ) (χ : CentralTwo) :
    (physicalBlock χ (activeCentralExpansion b)).trace.re =
      4 * ∑ w, b (activePauliLabel 0) w * centralCharacter w χ := by
  have h := physicalBlock_coordinate b (activePauliLabel 0) χ
  rw [identity_coordinate] at h
  linarith

private theorem trace_positive_implies_count_positive {P : RegisterMatrix 2} (hP : P.IsHermitian)
    (ht : 0 < P.trace.re) : 0 < positiveCount hP := by
  by_contra! h
  have hn := neg_psd_of_positiveCount_zero hP (Nat.eq_zero_of_le_zero h)
  have htr := (Complex.le_def.mp hn.trace_nonneg).1
  rw [Matrix.trace_neg,Complex.neg_re,Complex.zero_re] at htr
  linarith

private theorem zero_matrix_of_trace_zero_count_zero {P : RegisterMatrix 2} (hP : P.IsHermitian)
    (ht : P.trace = 0) (hc : positiveCount hP = 0) : P = 0 := by
  by_contra h
  exact (Nat.lt_irrefl 0) (hc ▸ (positive_negative_counts_pos hP ht h).1)

private theorem block_count_eq_one_sum (b : PauliLabel 2 → CentralTwo → ℝ)
    (hpos : positiveCount (expansion_hermitian b) = 1) :
    ∑ χ, positiveCount (block_hermitian b χ) = 1 := by
  have he := activeCentralExpansion_eq_blockDiagonal b
  have hBD : ((Matrix.blockDiagonal (fun χ => physicalBlock χ (activeCentralExpansion b))).submatrix
      blockIndexEquiv.symm blockIndexEquiv.symm).IsHermitian := he ▸ expansion_hermitian b
  have h := positiveCount_physical_block_diagonal _ (block_hermitian b) hBD
  have hcount {X Y : RegisterMatrix 4} (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
      positiveCount hX = positiveCount hY := by
    subst Y
    rfl
  exact h.symm.trans ((hcount he _ _).symm.trans hpos)

private theorem no_one_positive_if_all_block_traces_zero
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (hpos : positiveCount (expansion_hermitian b) = 1)
    (htrace : ∀ χ, (physicalBlock χ (activeCentralExpansion b)).trace.re = 0)
    (a : ActiveFour) (ha : a ≠ 0)
    (hmissing : ∀ x, x ≠ 0 → x ≠ a → ∃ w, b (activePauliLabel x) w = 0) : False := by
  classical
  let M := activeCentralExpansion b
  let B (χ : CentralTwo) := physicalBlock χ M
  let p (χ : CentralTwo) := positiveCount (block_hermitian b χ)
  have hsum : ∑ χ, p χ = 1 := block_count_eq_one_sum b hpos
  obtain ⟨χ,hχ⟩ : ∃ χ, 0 < p χ := by
    by_contra! h
    rw [Finset.sum_eq_zero (fun χ _ => Nat.eq_zero_of_le_zero (h χ))] at hsum
    contradiction
  have hχone : p χ = 1 := by
    have hle := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ χ)
    omega
  have hzero (ψ : CentralTwo) (hψ : ψ ≠ χ) : B ψ = 0 := by
    have hle : p ψ + p χ ≤ ∑ i, p i := by
      calc
        _ = ∑ i ∈ ({ψ,χ} : Finset CentralTwo), p i := by simp [hψ]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    apply zero_matrix_of_trace_zero_count_zero (block_hermitian b ψ)
    · apply Complex.ext
      · exact htrace ψ
      · rw [(block_hermitian b ψ).trace_eq_sum_eigenvalues]
        simp
    · change p ψ = 0
      omega
  have hcoords (x : ActiveFour) (hx : x ≠ a) :
      (observableCoordinate (B χ) (activePauliLabel x)).re = 0 := by
    by_cases hx0 : x = 0
    · rw [hx0,identity_coordinate,htrace χ,zero_div]
    · obtain ⟨w,hw⟩ := hmissing x hx0 hx
      have h := physicalBlock_walsh_missing b (activePauliLabel x) w hw
      rw [Finset.sum_eq_single χ] at h
      · apply (mul_eq_zero.mp h).resolve_left
        simp only [centralCharacter]
        split <;> norm_num
      · intro ψ _ hψ
        change centralCharacter w ψ * (observableCoordinate (B ψ) (activePauliLabel x)).re = 0
        simp [hzero ψ hψ,observableCoordinate]
      · simp
  have hz := active_sum_eq_zero_of_one_direction (B χ) (block_hermitian b χ) hχone.le a ha hcoords
  exact zero_ne_one ((show p χ = 0 from by
    unfold p positiveCount
    apply Fintype.card_eq_zero_iff.mpr
    have hEig := (block_hermitian b χ).eigenvalues_eq_zero_iff.mpr hz
    exact ⟨fun i => (by simpa only [congrFun hEig i.val,Pi.zero_apply,lt_self_iff_false]
      using i.property : False)⟩).symm.trans hχone)

private theorem zero_fibre_identity : physicalFibreLabel (0,0) = (0 : PauliLabel 4) := by decide

/-- A thirteen-omission separation in the rank-four chart must omit at
least two nonidentity observables along the pure-central axes. -/
theorem rank_four_thirteen_aligned_more_than_one_omitted_centre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres S)) = ⊤)
    (v : CentralTwo) (hcentre : ∀ w, w ≠ 0 → w ≠ v → physicalFibreLabel (0,w) ∈ S) :
    False := by
  classical
  have hId := identity_retained_at_thirteen hUDP hbad hcard
  obtain ⟨a,⟨ha0,_⟩,ha⟩ := rank_four_thirteen_aligned_unique_complete_fibre hUDP hbad hcard hform hspan
  obtain ⟨H,hH,hP,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨b,hb,hmiss⟩ := exists_normal_form_expansion hH hform
  have hpos : positiveCount (expansion_hermitian b) = 1 := by cases hb; exact hP
  have hzeroCoeff (w : CentralTwo) (hw : w ≠ v) : b (activePauliLabel 0) w = 0 := by
    apply hmiss 0 w
    by_cases h : w = 0
    · rw [h]
      change ¬ (physicalFibreLabel (0,0) ∉ S)
      rw [zero_fibre_identity]
      exact not_not.mpr hId
    · exact not_not.mpr (hcentre _ h hw)
  have ht (χ : CentralTwo) : (physicalBlock χ (activeCentralExpansion b)).trace.re =
      4 * (b (activePauliLabel 0) v * centralCharacter v χ) := by
    rw [block_trace_formula,Finset.sum_eq_single v]
    · intro w _ hw
      rw [hzeroCoeff w hw,zero_mul]
    · simp
  have hv : b (activePauliLabel 0) v = 0 := by
    by_cases h : v = 0
    · rw [h]
      exact hmiss 0 0 (not_not.mpr (zero_fibre_identity.symm ▸ hId))
    · by_contra hv
      have hSigns : ∀ w : CentralTwo, w ≠ 0 →
          (∃ x y : CentralTwo, x ≠ y ∧
            w 0*x 0+w 1*x 1 = 0 ∧ w 0*y 0+w 1*y 1 = 0) ∧
          (∃ x y : CentralTwo, x ≠ y ∧
            w 0*x 0+w 1*x 1 = 1 ∧ w 0*y 0+w 1*y 1 = 1) := by decide
      have hPos2 : ∃ x y : CentralTwo, x ≠ y ∧
          0 < (physicalBlock x (activeCentralExpansion b)).trace.re ∧
          0 < (physicalBlock y (activeCentralExpansion b)).trace.re := by
        rcases lt_or_gt_of_ne hv with hn | hp
        · obtain ⟨x,y,hxy,hx,hy⟩ := (hSigns v h).2
          refine ⟨x,y,hxy,?_,?_⟩
          · rw [ht,centralCharacter,hx,ite_eq_right (by decide)]
            linarith
          · rw [ht,centralCharacter,hy,ite_eq_right (by decide)]
            linarith
        · obtain ⟨x,y,hxy,hx,hy⟩ := (hSigns v h).1
          refine ⟨x,y,hxy,?_,?_⟩
          · rw [ht,centralCharacter,hx,ite_eq_left rfl]
            linarith
          · rw [ht,centralCharacter,hy,ite_eq_left rfl]
            linarith
      obtain ⟨x,y,hxy,hx,hy⟩ := hPos2
      let p (χ : CentralTwo) := positiveCount (block_hermitian b χ)
      have hsum : ∑ χ, p χ = 1 := block_count_eq_one_sum b hpos
      have hxp : 0 < p x := trace_positive_implies_count_positive (block_hermitian b x) hx
      have hyp : 0 < p y := trace_positive_implies_count_positive (block_hermitian b y) hy
      have hle : p x + p y ≤ ∑ i, p i := by
        calc
          _ = ∑ i ∈ ({x,y} : Finset CentralTwo), p i := by simp [hxy]
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  apply no_one_positive_if_all_block_traces_zero b hpos (fun χ => by rw [ht,hv,zero_mul,mul_zero]) a ha0
  intro x hx0 hxa
  obtain ⟨w,hw⟩ := exists_permitted_fibre_value (fibre (physicalOmittedFibres S) x)
  rcases hw with hw | hw
  · exact (hxa (ha x ⟨hx0,hw⟩)).elim
  · exact ⟨w,hmiss x w (fun h => hw (mem_fibre.mpr h))⟩

noncomputable def chartOmissions (S : Set (PauliLabel 4)) : Finset FibreLabel := by
  classical
  exact univ.filter fun p => p ∈ physicalOmittedFibres S

theorem chartOmissions_mem (S : Set (PauliLabel 4)) (p : FibreLabel) :
    p ∈ chartOmissions S ↔ p ∈ physicalOmittedFibres S := by
  classical
  simp [chartOmissions]

theorem chartOmissions_card (S : Set (PauliLabel 4))
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q) :
    (chartOmissions S).card = (omittedLabels S).card := by
  classical
  have h : (chartOmissions S).image physicalFibreLabel = omittedLabels S := by
    ext q
    rw [mem_image,mem_omittedLabels]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (chartOmissions_mem S p).mp hp
    · intro hq
      obtain ⟨p,rfl⟩ := hform q hq
      exact ⟨p,(chartOmissions_mem S _).mpr hq,rfl⟩
  rw [← h,card_image_of_injective _ physicalFibreLabel_injective]

private theorem chart_omission_sum (S : Set (PauliLabel 4)) :
    (chartOmissions S).card = ∑ x : ActiveFour, (fibre (physicalOmittedFibres S) x).card := by
  classical
  let D := chartOmissions S
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply Finset.sum_congr rfl
  intro x _
  have hh : D.filter (fun p => p.1 = x) = (fibre (physicalOmittedFibres S) x).image (fun w => (x,w)) := by
    ext p
    rcases p with ⟨y,w⟩
    simp only [D,mem_filter,chartOmissions_mem,mem_image,mem_fibre,Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨w,h,rfl,rfl⟩
    · rintro ⟨z,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
  rw [hh,card_image_of_injective _ (fun w z h => congrArg Prod.snd h)]

private theorem basis_support_has_compatible_fibre {T : Set FibreLabel}
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (D : Finset ActiveFour) (hD : ∀ x, x ∈ D ↔ x ≠ 0 ∧ (fibre T x).Nonempty)
    (hcard : D.card ≤ 4) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  have hspanD : Submodule.span (ZMod 2) (D : Set ActiveFour) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    by_cases h : p.1 = 0
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ((hD p.1).mpr ⟨h,⟨p.2,mem_fibre.mpr hp⟩⟩)
  have hdim : Module.finrank (ZMod 2) ActiveFour = 4 := by simp [ActiveFour]
  have hle := finrank_span_finset_le_card (R := ZMod 2) D
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (D : Set ActiveFour)) ≤ D.card at hle
  rw [hspanD,finrank_top,hdim] at hle
  have hdc : D.card = 4 := le_antisymm hcard hle
  let B := basisOfTopLeSpanOfCardEqFinrank (fun x : D => x.val)
    (by
      have hRange : Set.range (fun x : D => x.val) = (D : Set ActiveFour) := by
        ext x
        simp
      rw [hRange,hspanD])
    (by rw [Fintype.card_coe,hdc,hdim])
  choose w hw using (fun i : D => exists_permitted_fibre_value (fibre T i.val))
  let z := B.constr (ZMod 2) w
  refine ⟨z,fun x hx => ?_⟩
  by_cases h : x ∈ D
  · let i : D := ⟨x,h⟩
    have hB : B i = x := by
      unfold B
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    have hz : z (B i) = w i := B.constr_basis _ _ _
    rw [← hB,hz]
    simpa only [hB] using (show permittedFibreValue (fibre T (B i)) (w i) by
      rw [hB]; exact hw i)
  · exact Or.inr (fun hm => h ((hD x).mpr ⟨hx,⟨z x,hm⟩⟩))

/-- If a rank-four separation occurs at thirteen omissions, its aligned
chart omits all three nonidentity pure-central observables. -/
theorem rank_four_thirteen_aligned_all_centres_omitted {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres S)) = ⊤)
    (v : CentralTwo) (hv : v ≠ 0) : physicalFibreLabel (0,v) ∉ S := by
  classical
  intro hvS
  let T := physicalOmittedFibres S
  let P := fibre T 0
  have hId := identity_retained_at_thirteen hUDP hbad hcard
  have hP0 : (0 : CentralTwo) ∉ P := by
    intro h
    have hh : physicalFibreLabel (0,0) ∉ S := mem_fibre.mp h
    exact hh (zero_fibre_identity.symm ▸ hId)
  have hPv : v ∉ P := fun h => (mem_fibre.mp h : (0,v) ∈ T) hvS
  have hP2 : P.card ≤ 2 := by
    have hSub : P ⊆ ((univ : Finset CentralTwo).erase 0).erase v := by
      intro w hw
      exact mem_erase.mpr ⟨fun h => hPv (h ▸ hw),mem_erase.mpr ⟨fun h => hP0 (h ▸ hw),mem_univ _⟩⟩
    have hc : ∀ v : CentralTwo, v ≠ 0 → (((univ : Finset CentralTwo).erase 0).erase v).card = 2 := by decide
    exact (card_le_card hSub).trans_eq (hc v hv)
  have hPC : P.card = 2 := by
    by_contra h
    have hP1 : P.card ≤ 1 := by omega
    have hChoose : ∃ w : CentralTwo, ∀ x ∈ P, x = w := by
      by_cases he : P.Nonempty
      · obtain ⟨w,hw⟩ := he
        exact ⟨w,fun x hx => Finset.card_le_one.mp hP1 x hx w hw⟩
      · exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩
    obtain ⟨w,hw⟩ := hChoose
    exact rank_four_thirteen_aligned_more_than_one_omitted_centre hUDP hbad hcard hform hspan w
      (fun x _ hne => by
        by_contra hMissing
        exact hne (hw x (mem_fibre.mpr hMissing)))
  obtain ⟨a,⟨ha0,ha⟩,_⟩ :=
    rank_four_thirteen_aligned_unique_complete_fibre hUDP hbad hcard hform hspan
  let D := (univ : Finset ActiveFour).filter (fun x => x ≠ 0 ∧ (fibre T x).Nonempty)
  have hD (x : ActiveFour) : x ∈ D ↔ x ≠ 0 ∧ (fibre T x).Nonempty := by simp [D]
  have haD : a ∈ D := (hD _).mpr ⟨ha0,by rw [ha]; exact ⟨0,mem_univ _⟩⟩
  have hNoSingleton (x : ActiveFour) (hx : x ∈ D) : 2 ≤ (fibre T x).card := by
    by_contra hh
    have hc : (fibre T x).card = 1 := by
      have hPos := Finset.card_pos.mpr ((hD x).mp hx).2
      omega
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
    obtain ⟨z,hz,hPz⟩ : ∃ z z' : CentralTwo, P = {z,z'} := by
      exact Finset.card_eq_two.mp hPC |>.imp fun _ h => h.imp fun _ h' => h'.2
    have hCentre (u : CentralTwo) (_ : u ≠ 0) (hu : u ≠ z) (hu' : u ≠ hz) :
        activeCentralLabel (activePauliLabel 0) u ∈ S := by
      by_contra h
      have hm : u ∈ P := mem_fibre.mpr h
      rw [hPz] at hm
      simp [hu,hu'] at hm
    apply hbad
    refine pauliUDA_of_thirteen_with_two_central_frequencies_and_singleton hUDP hcard hform
      z hz hCentre (activePauliLabel x) w ?_ ?_
    · exact mem_fibre.mp (hw.symm ▸ mem_singleton_self _)
    · intro u hu
      by_contra h
      have hm : u ∈ fibre T x := mem_fibre.mpr h
      rw [hw,Finset.mem_singleton] at hm
      exact hu hm
  have hBudget : ∑ x : ActiveFour, (fibre T x).card = 13 :=
    (chart_omission_sum S).symm.trans ((chartOmissions_card S hform).trans hcard)
  have hterms : ∑ x ∈ insert 0 D, (fibre T x).card = ∑ x : ActiveFour, (fibre T x).card := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hnot
    have h0 : x ≠ 0 := fun h => hnot (mem_insert.mpr (Or.inl h))
    have hD' : x ∉ D := fun hx => hnot (mem_insert.mpr (Or.inr hx))
    exact card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun h => hD' ((hD x).mpr ⟨h0,h⟩)))
  have h0D : (0 : ActiveFour) ∉ D := fun h => ((hD 0).mp h).1 rfl
  rw [← hterms,Finset.sum_insert h0D,show (fibre T 0).card = 2 from hPC,
    ← Finset.sum_erase_add _ _ haD,ha,card_univ,show Fintype.card CentralTwo = 4 by decide] at hBudget
  have hLower : (D.erase a).card * 2 ≤ ∑ x ∈ D.erase a, (fibre T x).card := by
    calc
      _ = ∑ _x ∈ D.erase a, (2 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hNoSingleton x (mem_erase.mp hx).2)
  rw [Finset.card_erase_of_mem haD] at hLower
  have hSmall : D.card ≤ 4 := by omega
  exact rank_four_thirteen_aligned_no_compatible_fibre hUDP hbad hcard hform hspan
    (basis_support_has_compatible_fibre hspan D hD hSmall)

end PauliTomography

#print axioms PauliTomography.rank_four_thirteen_aligned_more_than_one_omitted_centre
#print axioms PauliTomography.rank_four_thirteen_aligned_all_centres_omitted
