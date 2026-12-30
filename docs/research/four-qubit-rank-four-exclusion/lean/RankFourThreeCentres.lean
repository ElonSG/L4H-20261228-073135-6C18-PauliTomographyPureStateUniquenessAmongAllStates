import RankFourCentreTrace

open Finset Matrix Unitary

namespace PauliTomography

private abbrev Tail := Fin 3 → ZMod 2

private def tailValue (u : Tail) (x : CentralTwo × CentralTwo × CentralTwo) : CentralTwo :=
  u 0 • x.1 + u 1 • x.2.1 + u 2 • x.2.2

private def tailAssignments : Finset (CentralTwo × CentralTwo × CentralTwo) :=
  univ.filter fun x => x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0

private def tailHit (r : Tail × CentralTwo) : Finset (CentralTwo × CentralTwo × CentralTwo) :=
  tailAssignments.filter fun x => tailValue r.1 x = r.2

private theorem tailAssignments_card : tailAssignments.card = 27 := by decide

private theorem tailHit_card_le :
    ∀ r : Tail × CentralTwo, r.1 ≠ 0 → (tailHit r).card ≤ 9 := by decide

private theorem tailHit_full_iff :
    ∀ r : Tail × CentralTwo, r.1 ≠ 0 →
      ((tailHit r).card = 9 ↔
        ((∃ i : Fin 3, r.1 = Pi.single i 1) ∧ r.2 ≠ 0) ∨
          ((∃ i j : Fin 3, i ≠ j ∧ r.1 = Pi.single i 1 + Pi.single j 1) ∧ r.2 = 0)) := by decide

private theorem tail_atom_ne_two :
    ∀ i j k : Fin 3, j ≠ k → (Pi.single i 1 : Tail) ≠ Pi.single j 1 + Pi.single k 1 := by decide

private theorem different_full_tailHits_intersect :
    ∀ r s : Tail × CentralTwo, r.1 ≠ 0 → s.1 ≠ 0 →
      (tailHit r).card = 9 → (tailHit s).card = 9 → r.1 ≠ s.1 →
      (tailHit r ∩ tailHit s).Nonempty := by decide

private theorem exists_good_tail_assignment (D : Finset (Tail × CentralTwo))
    (hD : D.card ≤ 3) (h0 : ∀ r ∈ D, r.1 ≠ 0)
    (hNoComplete : ∀ i : Fin 3,
      ∃ v : CentralTwo, v ≠ 0 ∧ (Pi.single i 1,v) ∉ D) :
    ∃ x ∈ tailAssignments, ∀ r ∈ D, tailValue r.1 x ≠ r.2 := by
  classical
  by_contra! h
  have hAll : D.biUnion tailHit = tailAssignments := by
    ext x
    constructor
    · intro hx
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hr).1
    · intro hx
      obtain ⟨r,hr,heq⟩ := h x hx
      exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,heq⟩⟩
  have hsum : 27 ≤ ∑ r ∈ D, (tailHit r).card := by
    simpa only [hAll,tailAssignments_card] using (Finset.card_biUnion_le (s := D) (t := tailHit))
  have hcap (E : Finset (Tail × CentralTwo)) (hE : E ⊆ D) :
      ∑ r ∈ E, (tailHit r).card ≤ E.card * 9 := by
    calc
      _ ≤ ∑ _r ∈ E, (9 : ℕ) := Finset.sum_le_sum (fun r hr => tailHit_card_le r (h0 r (hE hr)))
      _ = _ := by simp
  have hD3 : D.card = 3 := by
    have hh := hcap D (Finset.Subset.refl _)
    omega
  have hFull (r : Tail × CentralTwo) (hr : r ∈ D) : (tailHit r).card = 9 := by
    have hOthers := hcap (D.erase r) (Finset.erase_subset _ _)
    rw [card_erase_of_mem hr,hD3] at hOthers
    have he := Finset.sum_erase_add D (fun r => (tailHit r).card) hr
    have hbound := tailHit_card_le r (h0 r hr)
    omega
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hSame (s : Tail × CentralTwo) (hs : s ∈ D) : s.1 = r.1 := by
    by_contra hne
    have hrs : r ≠ s := fun h => hne (congrArg Prod.fst h.symm)
    obtain ⟨x,hx⟩ := different_full_tailHits_intersect r s (h0 r hr) (h0 s hs)
      (hFull r hr) (hFull s hs) (Ne.symm hne)
    have hxcard : 0 < (tailHit r ∩ tailHit s).card := card_pos.mpr ⟨x,hx⟩
    let E := (D.erase r).erase s
    have hs' : s ∈ D.erase r := mem_erase.mpr ⟨Ne.symm hrs,hs⟩
    have hE1 : E.card = 1 := by rw [show E = (D.erase r).erase s from rfl,card_erase_of_mem hs',
      card_erase_of_mem hr,hD3]
    have hSplit : D.biUnion tailHit = (tailHit r ∪ tailHit s) ∪ E.biUnion tailHit := by
      have hDe : D = insert r (insert s E) := by
        rw [show E = (D.erase r).erase s from rfl,insert_erase hs',insert_erase hr]
      nth_rw 1 [hDe]
      rw [biUnion_insert,biUnion_insert,union_assoc]
    have hUnion := card_union_add_card_inter (tailHit r) (tailHit s)
    have hEbound := (Finset.card_biUnion_le (s := E) (t := tailHit)).trans
      (hcap E ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    have hFinal := card_union_le (tailHit r ∪ tailHit s) (E.biUnion tailHit)
    rw [← hSplit,hAll,tailAssignments_card] at hFinal
    rw [hFull r hr,hFull s hs] at hUnion
    omega
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, r.1 = Pi.single i 1 := by
    by_contra hNone
    have hVal (s : Tail × CentralTwo) (hs : s ∈ D) : s.2 = 0 := by
      rcases (tailHit_full_iff s (h0 s hs)).mp (hFull s hs) with ⟨⟨i,hi⟩,_⟩ | ⟨_,hz⟩
      · exact (hNone ⟨i,(hSame s hs).symm.trans hi⟩).elim
      · exact hz
    have hD1 : D.card ≤ 1 := Finset.card_le_one.mpr (fun s hs t ht =>
      Prod.ext ((hSame s hs).trans (hSame t ht).symm) ((hVal s hs).trans (hVal t ht).symm))
    omega
  obtain ⟨v,hv,hMissing⟩ := hNoComplete i
  let E := (univ : Finset CentralTwo).erase 0 |>.erase v
  have hE2 : E.card = 2 := (show ∀ v : CentralTwo, v ≠ 0 →
    (((univ : Finset CentralTwo).erase 0).erase v).card = 2 by decide) v hv
  have hSub : D.image Prod.snd ⊆ E := by
    rintro w hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
    have h0s : s.2 ≠ 0 := by
      rcases (tailHit_full_iff s (h0 s hs)).mp (hFull s hs) with ⟨_,hz⟩ | ⟨⟨j,k,hjk,he⟩,_⟩
      · exact hz
      · exact (tail_atom_ne_two i j k hjk (hi.symm.trans ((hSame s hs).symm.trans he))).elim
    have hsv : s.2 ≠ v := by
      intro hh
      apply hMissing
      rw [← hh,← hi,← hSame s hs]
      exact hs
    exact mem_erase.mpr ⟨hsv,mem_erase.mpr ⟨h0s,mem_univ _⟩⟩
  have hInj : (D : Set (Tail × CentralTwo)).InjOn Prod.snd := by
    intro s hs t ht heq
    exact Prod.ext ((hSame s hs).trans (hSame t ht).symm) heq
  have hBad := card_le_card hSub
  rw [card_image_of_injOn hInj,hD3,hE2] at hBad
  omega

private theorem exists_omitted_basis {T : Set FibreLabel}
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (a : ActiveFour) (ha : a ≠ 0) (hcomplete : fibre T a = univ) :
    ∃ B : Module.Basis (Fin 4) (ZMod 2) ActiveFour,
      B 0 = a ∧ ∀ i : Fin 3, (fibre T (B i.succ)).Nonempty := by
  classical
  have hmem : a ∈ activeProjections T :=
    ⟨(a,0),mem_fibre.mp (hcomplete ▸ mem_univ 0),rfl⟩
  have hLI : LinearIndepOn (ZMod 2) id ({a} : Set ActiveFour) :=
    (linearIndepOn_singleton_iff (ZMod 2)).mpr ha
  obtain ⟨W,hW,haW,hSpanW,hLinW⟩ := exists_linearIndepOn_id_extension hLI
    (Set.singleton_subset_iff.mpr hmem)
  let : Fintype W := Fintype.ofFinite W
  have hTop : (⊤ : Submodule (ZMod 2) ActiveFour) ≤
       Submodule.span (ZMod 2) (Set.range fun x : W => x.val) := by
    rw [Subtype.range_coe_subtype,← hspan]
    exact Submodule.span_le.mpr hSpanW
  let b : Module.Basis W (ZMod 2) ActiveFour := Module.Basis.mk hLinW.linearIndependent_restrict hTop
  have hco (x : W) : b x = x.val := Module.Basis.mk_apply _ _ _
  have hc : Fintype.card W = 4 := by rw [← Module.finrank_eq_card_basis b]; simp [ActiveFour]
  let e : Fin 4 ≃ W := (Fintype.equivFinOfCardEq hc).symm
  let i : W := ⟨a,haW (Set.mem_singleton a)⟩
  let f : Fin 4 ≃ W := (Equiv.swap 0 (e.symm i)).trans e
  let B := b.reindex f.symm
  have hB (j : Fin 4) : B j = (f j).val := by simp [B,hco]
  refine ⟨B,?_,fun j => ?_⟩
  · rw [hB]
    simp [f]
    rfl
  · obtain ⟨p,hp,he⟩ := hW (f j.succ).property
    exact ⟨p.2,mem_fibre.mpr (by rw [hB,← he]; exact hp)⟩

private def tailOf (u : ActiveFour) : Tail := fun i => u i.succ

private def liftTail (u : Tail) : ActiveFour := Fin.cons 0 u

private def colourAssignment (y : CentralTwo) (x : CentralTwo × CentralTwo × CentralTwo) :
    Fin 4 → CentralTwo := ![y,x.1,x.2.1,x.2.2]

private theorem evaluate_colourAssignment (u : ActiveFour) (y : CentralTwo)
    (x : CentralTwo × CentralTwo × CentralTwo) :
    ∑ i, u i • colourAssignment y x i = u 0 • y + tailValue (tailOf u) x := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  simp [colourAssignment,tailValue,tailOf]

private theorem zero_head_eq_liftTail (u : ActiveFour) (h : u 0 = 0) :
    u = liftTail (tailOf u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · rfl

private theorem liftTail_atom (i : Fin 3) : liftTail (Pi.single i 1) = activeUnit i.succ :=
  (show ∀ i : Fin 3, liftTail (Pi.single i 1) = activeUnit i.succ by decide) i

private theorem nonzero_coordinates (u : ActiveFour) (h : u ≠ 0) (h0 : u 0 = 0) :
    tailOf u ≠ 0 := by
  intro hz
  exact h ((zero_head_eq_liftTail u h0).trans (hz.symm ▸ (show liftTail 0 = 0 by decide)))

private theorem exists_assign_avoid_three (D : Finset (ActiveFour × CentralTwo))
    (hD : D.card ≤ 3) (h0 : ∀ r ∈ D, r.1 ≠ 0)
    (hNoComplete : ∀ i : Fin 3,
      ∃ v : CentralTwo, v ≠ 0 ∧ (activeUnit i.succ,v) ∉ D) :
    ∃ y : CentralTwo, ∃ x ∈ tailAssignments,
      ∀ r ∈ D, (∑ i, r.1 i • colourAssignment y x i) ≠ r.2 := by
  classical
  let E := D.filter fun r => r.1 0 = 0
  let F := E.image (fun r => (tailOf r.1,r.2))
  have hF : F.card ≤ 3 := card_image_le.trans ((card_filter_le _ _).trans hD)
  have hF0 (r : Tail × CentralTwo) (hr : r ∈ F) : r.1 ≠ 0 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact nonzero_coordinates s.1 (h0 s (mem_filter.mp hs).1) (mem_filter.mp hs).2
  have hG (i : Fin 3) : ∃ v : CentralTwo, v ≠ 0 ∧ (Pi.single i 1,v) ∉ F := by
    obtain ⟨v,hv,hm⟩ := hNoComplete i
    refine ⟨v,hv,fun h => ?_⟩
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    have ht : tailOf s.1 = Pi.single i 1 := congrArg Prod.fst he
    have hsnd : s.2 = v := congrArg Prod.snd he
    have h1 := zero_head_eq_liftTail s.1 (mem_filter.mp hs).2
    rw [ht,liftTail_atom] at h1
    have hEq : s = (activeUnit i.succ,v) := Prod.ext h1 hsnd
    exact hm (hEq ▸ (mem_filter.mp hs).1)
  obtain ⟨x,hx,hGood⟩ := exists_good_tail_assignment F hF hF0 hG
  let J := D.filter fun r => r.1 0 ≠ 0
  let ban := J.image fun r => r.2 - tailValue (tailOf r.1) x
  have hban : ban.card ≤ 3 := card_image_le.trans ((card_filter_le _ _).trans hD)
  obtain ⟨y,hy⟩ : ∃ y : CentralTwo, y ∉ ban := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h,card_univ,show Fintype.card CentralTwo = 4 by decide] at hban
    omega
  refine ⟨y,x,hx,fun r hr hbad => ?_⟩
  rw [evaluate_colourAssignment] at hbad
  by_cases he : r.1 0 = 0
  · rw [he,zero_smul,zero_add] at hbad
    exact hGood ((tailOf r.1,r.2)) (mem_image_of_mem _ (mem_filter.mpr ⟨hr,he⟩)) hbad
  · have he' := (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ he
    rw [he',one_smul] at hbad
    exact hy (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,he⟩,(eq_sub_of_add_eq hbad).symm⟩)

private theorem coeffBasis_unit (B : Module.Basis (Fin 4) (ZMod 2) ActiveFour) (i : Fin 4) :
    B.equivFun (B i) = activeUnit i := by
  funext j
  rw [Module.Basis.equivFun_apply,Module.Basis.repr_self]
  simp [activeUnit,Pi.single_apply,Finsupp.single_apply,eq_comm]

private theorem colourAssignment_tail_ne_zero (y : CentralTwo)
    {x : CentralTwo × CentralTwo × CentralTwo} (hx : x ∈ tailAssignments) (i : Fin 3) :
    colourAssignment y x i.succ ≠ 0 := by
  have h := (mem_filter.mp hx).2
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- The complete-fibre chart with all three pure centres omitted and
thirteen total omissions admits a compatible linear frequency choice. -/
theorem rank_four_three_centres_compatible {S : Set (PauliLabel 4)}
    (hcard : (omittedLabels S).card = 13) (hIdentity : (0 : PauliLabel 4) ∈ S)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres S)) = ⊤)
    (hcentres : ∀ w : CentralTwo, w ≠ 0 → physicalFibreLabel (0,w) ∉ S)
    (a : ActiveFour) (ha0 : a ≠ 0) (ha : fibre (physicalOmittedFibres S) a = univ)
    (hu : ∀ x : ActiveFour, x ≠ 0 → x ≠ a → fibre (physicalOmittedFibres S) x ≠ univ) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre (physicalOmittedFibres S)) z := by
  classical
  let T := physicalOmittedFibres S
  obtain ⟨B,hB0,hBasis⟩ := exists_omitted_basis hspan a ha0 ha
  choose w hw using hBasis
  let Bshift := B.constr (ZMod 2) (Fin.cons 0 w)
  have hBshift (i : Fin 3) : Bshift (B i.succ) = w i :=
    B.constr_basis _ _ _
  have hBa (i : Fin 3) : B i.succ ≠ a := by
    rw [← hB0]
    exact fun h => Fin.succ_ne_zero i (B.injective h)
  let Z := ((univ : Finset CentralTwo).erase 0).image (fun v => ((0,v) : FibreLabel))
  let A := (univ : Finset CentralTwo).image (fun v => ((a,v) : FibreLabel))
  let M := (univ : Finset (Fin 3)).image (fun i => ((B i.succ,w i) : FibreLabel))
  let K := Z ∪ A ∪ M
  have hZ (p : FibreLabel) : p ∈ Z ↔ p.1 = 0 ∧ p.2 ≠ 0 := by
    rcases p with ⟨x,v⟩
    simp [Z, and_comm,eq_comm]
  have hA (p : FibreLabel) : p ∈ A ↔ p.1 = a := by
    rcases p with ⟨x,v⟩
    simp [A,eq_comm]
  have hM (p : FibreLabel) : p ∈ M ↔ ∃ i, (B i.succ,w i) = p := by simp [M]
  have hZA : Disjoint Z A := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact ha0 (((hA p).mp hq).symm.trans ((hZ p).mp hp).1)
  have hZAM : Disjoint (Z ∪ A) M := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i,rfl⟩ := (hM p).mp hq
    rcases mem_union.mp hp with hp | hp
    · exact B.ne_zero _ ((hZ _).mp hp).1
    · exact hBa i ((hA _).mp hp)
  have hZcard : Z.card = 3 := by
    unfold Z
    rw [card_image_of_injective _ (fun v u h => congrArg Prod.snd h)]
    decide
  have hAcard : A.card = 4 := by
    unfold A
    rw [card_image_of_injective _ (fun v u h => congrArg Prod.snd h)]
    decide
  have hMcard : M.card = 3 := by
    unfold M
    rw [card_image_of_injective _ (fun i j h => Fin.succ_inj.mp (B.injective (congrArg Prod.fst h)))]
    simp
  have hKcard : K.card = 10 := by
    rw [show K = Z ∪ A ∪ M from rfl,card_union_of_disjoint hZAM,card_union_of_disjoint hZA,
      hZcard,hAcard,hMcard]
  have hKsub : K ⊆ chartOmissions S := by
    intro p hp
    apply (chartOmissions_mem S p).mpr
    rcases mem_union.mp hp with hp | hp
    · rcases mem_union.mp hp with hp | hp
      · have h := (hZ _).mp hp
        exact (Prod.ext h.1 rfl : p = (0,p.2)).symm ▸ hcentres p.2 h.2
      · have h := (hA _).mp hp
        exact (Prod.ext h rfl : p = (a,p.2)).symm ▸ mem_fibre.mp (ha ▸ mem_univ p.2)
    · obtain ⟨i,rfl⟩ := (hM p).mp hp
      exact mem_fibre.mp (hw i)
  let E := chartOmissions S \ K
  have hEcard : E.card = 3 := by
    rw [show E = chartOmissions S \ K from rfl,card_sdiff_of_subset hKsub,chartOmissions_card S hform,
      hcard,hKcard]
  let normalize (p : FibreLabel) : ActiveFour × CentralTwo := (B.equivFun p.1,p.2 - Bshift p.1)
  let D := E.image normalize
  have hD : D.card ≤ 3 := card_image_le.trans_eq hEcard
  have hD0 (p : ActiveFour × CentralTwo) (hp : p ∈ D) : p.1 ≠ 0 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    intro h
    have hq0 : q.1 = 0 := B.equivFun.injective (h.trans B.equivFun.map_zero.symm)
    have hc : q ∈ T := (chartOmissions_mem S q).mp (mem_sdiff.mp hq).1
    have hq2 : q.2 ≠ 0 := by
      intro hw0
      have he : q = (0,0) := Prod.ext hq0 hw0
      have hId : physicalFibreLabel (0,0) = (0 : PauliLabel 4) := by decide
      exact hc (by rw [he,hId]; exact hIdentity)
    exact (mem_sdiff.mp hq).2 (mem_union_left _ (mem_union_left _ ((hZ q).mpr ⟨hq0,hq2⟩)))
  have hDmissing (i : Fin 3) : ∃ v : CentralTwo, v ≠ 0 ∧ (activeUnit i.succ,v) ∉ D := by
    obtain ⟨v,hv⟩ := exists_permitted_fibre_value (fibre T (B i.succ))
    rcases hv with hv | hv
    · exact (hu _ (B.ne_zero _) (hBa i) hv).elim
    · refine ⟨v - w i,sub_ne_zero.mpr (fun h => hv (h ▸ hw i)),fun h => ?_⟩
      obtain ⟨p,hp,he⟩ := mem_image.mp h
      have hp1 := B.equivFun.injective ((congrArg Prod.fst he).trans (coeffBasis_unit B i.succ).symm)
      have hp2 : p.2 - Bshift p.1 = v - w i := congrArg Prod.snd he
      rw [hp1,hBshift] at hp2
      have hpv : p = (B i.succ,v) := Prod.ext hp1 (sub_left_inj.mp hp2)
      exact hv (mem_fibre.mpr (hpv ▸ (chartOmissions_mem S p).mp (mem_sdiff.mp hp).1))
  obtain ⟨y,x,hx,hGood⟩ := exists_assign_avoid_three D hD hD0 hDmissing
  let L := B.constr (ZMod 2) (colourAssignment y x)
  let z := Bshift + L
  refine ⟨z,fun u hu0 => ?_⟩
  by_cases hua : u = a
  · exact Or.inl (hua.symm ▸ ha)
  · right
    intro hMiss
    let p : FibreLabel := (u,z u)
    have hpT : p ∈ T := mem_fibre.mp hMiss
    have hpK : p ∉ K := by
      intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · exact hu0 ((hZ _).mp h).1
        · exact hua ((hA _).mp h)
      · obtain ⟨i,hi⟩ := (hM p).mp h
        have hu : u = B i.succ := (congrArg Prod.fst hi).symm
        have hh : z u = w i := (congrArg Prod.snd hi).symm
        rw [hu] at hh
        change Bshift (B i.succ) + L (B i.succ) = w i at hh
        rw [hBshift,show L (B i.succ) = colourAssignment y x i.succ from B.constr_basis _ _ _] at hh
        exact colourAssignment_tail_ne_zero y hx i (add_left_cancel (hh.trans (add_zero _).symm))
    have hpD : normalize p ∈ D := mem_image_of_mem _ (mem_sdiff.mpr ⟨(chartOmissions_mem S _).mpr hpT,hpK⟩)
    apply hGood (normalize p) hpD
    change ∑ i, B.equivFun u i • colourAssignment y x i = z u - Bshift u
    rw [← B.constr_apply_fintype (ZMod 2)]
    change L u = Bshift u + L u - Bshift u
    abel

/-- Rank four cannot occur in an aligned four-qubit UDP/UDA separation
with exactly thirteen omissions. -/
theorem rank_four_thirteen_aligned_uda {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres S)) = ⊤) :
    pauliUDA S := by
  by_contra hbad
  obtain ⟨a,⟨ha0,ha⟩,hUniq⟩ := rank_four_thirteen_aligned_unique_complete_fibre hUDP hbad hcard hform hspan
  have hId := identity_retained_at_thirteen hUDP hbad hcard
  have hCentre (w : CentralTwo) (hw : w ≠ 0) : physicalFibreLabel (0,w) ∉ S :=
    rank_four_thirteen_aligned_all_centres_omitted hUDP hbad hcard hform hspan w hw
  exact rank_four_thirteen_aligned_no_compatible_fibre hUDP hbad hcard hform hspan
    (rank_four_three_centres_compatible hcard hId hform hspan hCentre a ha0 ha
      (fun x hx hne hf => hne (hUniq x ⟨hx,hf⟩)))

/-- A four-qubit Pauli family with thirteen omissions and omitted
commutation rank four has UDA whenever it has UDP. -/
theorem four_qubit_uda_of_udp_thirteen_rank_four {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 13)
    (hRank : (omittedCommutationMatrix S).rank = 4) : pauliUDA S := by
  by_contra hbad
  have hc : ∃ a b : BinaryPauli 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      frozenBinaryPairing a b = 0 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0 := by
    by_cases hs : 6 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)
    · exact exists_central_pair_of_rank_gap S (by omega)
    · exact exists_central_pair_of_small_span S (by omega)
  obtain ⟨a,b,ha,hb,hab,hpair,hcomm⟩ := hc
  obtain ⟨U,e,s,hs,hU,hform,hpres⟩ := exists_central_clifford_alignment a b ha hb hab hpair hcomm
  have he (p q : PauliLabel 4) : commutationPairing (e p) (e q) = commutationPairing p q := by
    simp only [commutationPairing_eq_binary,hpres]
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hspan := physical_active_span_of_original_rank_four e he hform hRank.ge
  have hcard' := (omitted_card_image_eq e S).trans hcard
  have hgood := rank_four_thirteen_aligned_uda hUDP' hcard' hform hspan
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hk : InMeasurementKernel (e '' S) K :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hp : positiveCount hk.1 = 1 := (positiveCount_unitary_register U H hH.1 hk.1).trans hpos
  have hn : K ≠ 0 := by
    intro hz
    have hzero := hk.1.eigenvalues_eq_zero_iff.mpr hz
    have hcount : positiveCount hk.1 = 0 := by
      unfold positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hzero i.val,Pi.zero_apply,lt_self_iff_false]
        using i.property : False)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia (e '' S)).mp hgood _ hk hn).1
  omega

end PauliTomography

#print axioms PauliTomography.rank_four_three_centres_compatible
#print axioms PauliTomography.rank_four_thirteen_aligned_uda
#print axioms PauliTomography.four_qubit_uda_of_udp_thirteen_rank_four
