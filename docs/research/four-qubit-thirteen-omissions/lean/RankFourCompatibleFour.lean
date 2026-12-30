import RankFourFourMatching

open Finset

namespace PauliTomography

private def colourPairing (c d : ZMod 2 × ZMod 2) : ZMod 2 := c.1*d.2+c.2*d.1

private def tailFunctional (c : ZMod 2 × ZMod 2) : ActiveFour →ₗ[ZMod 2] ZMod 2 where
  toFun x := colourPairing (x 2,x 3) c
  map_add' x y := by simp only [colourPairing,Pi.add_apply]; ring
  map_smul' r x := by simp only [colourPairing,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem tail_eval (c : ZMod 2 × ZMod 2) (x : ActiveFour) :
    tailFunctional c x = colourPairing (x 2,x 3) c := rfl

private def colourDirection (c : ZMod 2 × ZMod 2) (i : ZMod 2) : ActiveFour := ![i,0,c.1,c.2]

private theorem colourDirection_orthogonal (c : ZMod 2 × ZMod 2) (i : ZMod 2) :
    colourDirection c i 1 = 0 := rfl

private theorem colourDirection_eq (x : ActiveFour) (hx : x 1 = 0) :
    x = colourDirection (x 2,x 3) (x 0) := by
  funext i
  fin_cases i <;> simp [colourDirection,hx]

private theorem tailFunctional_distinct (c d : ZMod 2 × ZMod 2) (hc : c ≠ 0) (hd : d ≠ 0)
    (hne : c ≠ d) : colourPairing c d = 1 := by
  have h : ∀ c d : ZMod 2 × ZMod 2, c ≠ 0 → d ≠ 0 → c ≠ d → colourPairing c d = 1 := by decide
  exact h c d hc hd hne

private theorem tailFunctional_self (c : ZMod 2 × ZMod 2) : colourPairing c c = 0 := by
  have h : ∀ c : ZMod 2 × ZMod 2, colourPairing c c = 0 := by decide
  exact h c

private def rankFourFrequency (c d : ZMod 2 × ZMod 2) (a b k m : CentralTwo) : ActiveFour →ₗ[ZMod 2] CentralTwo where
  toFun x := x 0 • (b - a) + tailFunctional d x • a + tailFunctional c x • k + x 1 • m
  map_add' x y := by
    simp only [Pi.add_apply,map_add,add_smul]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]

private theorem exists_value_outside_image (s : Finset FibreLabel) (f : FibreLabel → CentralTwo)
    (hcard : s.card ≤ 3) : ∃ c, ∀ x ∈ s, c ≠ f x := by
  classical
  have hc : Fintype.card CentralTwo = 4 := by simp [CentralTwo]
  have hlt : (s.image f).card < Fintype.card CentralTwo := by
    rw [hc]
    exact (Finset.card_image_le.trans hcard).trans_lt (by decide)
  obtain ⟨x,hx⟩ : ∃ x, x ∉ s.image f := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hlt
    exact (lt_irrefl _) hlt
  exact ⟨x,fun y hy he => hx (Finset.mem_image.mpr ⟨y,hy,he.symm⟩)⟩

/-- A complete first fibre under the four-matching restriction has a
compatible linear choice of frequencies. -/
theorem compatible_fibre_of_no_four_pairs_first {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ FourFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  obtain ⟨u,hu,hu₁⟩ := activeProjection_spans_iff_not_all_first_perp hspan
  obtain ⟨c,hc,hoff⟩ := exists_colour_with_at_most_three_other_labels hC hNo
    ⟨u,mem_nearFirst.mpr ⟨hu,hu₁⟩⟩
  have hpartner : ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ d, d ≠ 0 ∧ d ≠ c := by decide
  obtain ⟨d,hd,hdc⟩ := hpartner c hc
  obtain ⟨a,ha⟩ := exists_permitted_fibre_value (fibre T (colourDirection c 0))
  obtain ⟨b,hb⟩ := exists_permitted_fibre_value (fibre T (colourDirection c 1))
  let base (x : ActiveFour) := x 0 • (b-a) + tailFunctional d x • a
  obtain ⟨k,hk⟩ := exists_value_outside_image (offColour T c) (fun q => q.2 - base q.1) hoff
  let base' (x : ActiveFour) := base x + tailFunctional c x • k
  obtain ⟨m,hm⟩ := exists_value_outside_image (nearFirst T) (fun q => q.2 - base' q.1)
    (nearFirst_card_le_three hC hNo)
  let z := rankFourFrequency c d a b k m
  have hz (x : ActiveFour) : z x = base' x + x 1 • m := rfl
  have hbits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine ⟨z,fun x hx => ?_⟩
  by_cases hx₁ : x 1 = 0
  · by_cases hxC : (x 2,x 3) = 0
    · rcases hbits (x 0) with h0 | h0
      · have he : x = 0 := by
          rw [colourDirection_eq x hx₁,hxC,h0]
          decide
        exact (hx he).elim
      · have he : x = activeUnit 0 := by
          rw [colourDirection_eq x hx₁,hxC,h0]
          decide
        exact Or.inl (he.symm ▸ hC)
    · by_cases hxc : (x 2,x 3) = c
      · have hvd : tailFunctional d x = 1 := by
          rw [tail_eval,hxc]
          exact tailFunctional_distinct _ _ hc hd hdc.symm
        have hvc : tailFunctional c x = 0 := by rw [tail_eval,hxc,tailFunctional_self]
        rcases hbits (x 0) with h0 | h0
        · have hval : z x = a := by simp [hz,base',base,hx₁,h0,hvd,hvc]
          have he : x = colourDirection c 0 := (colourDirection_eq x hx₁).trans (by rw [hxc,h0])
          rwa [hval,he]
        · have hval : z x = b := by simp [hz,base',base,hx₁,h0,hvd,hvc]
          have he : x = colourDirection c 1 := (colourDirection_eq x hx₁).trans (by rw [hxc,h0])
          rwa [hval,he]
      · right
        intro h
        let q : FibreLabel := (x, z x)
        have hq : q ∈ offColour T c := mem_offColour.mpr ⟨mem_fibre.mp h,hx₁,hxC,hxc⟩
        apply hk q hq
        have hvc : tailFunctional c x = 1 := tailFunctional_distinct _ _ hxC hc hxc
        change k = z x - base x
        rw [hz]
        simp [base',hx₁,hvc,add_comm (base x)]
  · right
    intro h
    let q : FibreLabel := (x, z x)
    have hq : q ∈ nearFirst T := mem_nearFirst.mpr ⟨mem_fibre.mp h,hx₁⟩
    apply hm q hq
    have h1 := (hbits (x 1)).resolve_left hx₁
    change m = z x - base' x
    rw [hz]
    simp [h1,add_comm (base' x)]

/-- The choice remains valid after a symplectic relabelling of an arbitrary
complete nonzero direction. -/
theorem compatible_fibre_of_no_four_pairs {T : Set FibreLabel} (α : ActiveFour) (hα : α ≠ 0)
    (hC : fibre T α = univ) (hNo : ¬ FourFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  obtain ⟨e,he,hform⟩ := exists_active_transport α hα
  let T' : Set FibreLabel := {p | (e.symm p.1,p.2) ∈ T}
  have hf (x : ActiveFour) : fibre T' (e x) = fibre T x := by
    ext c
    simp only [mem_fibre,T',Set.mem_ofPred_eq,LinearEquiv.symm_apply_apply]
  have hC' : fibre T' (activeUnit 0) = univ := he ▸ (hf α).trans hC
  have hNo' : ¬ FourFibrePairs T' := by
    rintro ⟨f,hf',hp⟩
    let g : FibreLabel ↪ FibreLabel :=
      ⟨fun x => (e.symm x.1,x.2), by
        intro a b h
        have hfst : e.symm a.1 = e.symm b.1 := congrArg Prod.fst h
        have hsnd := congrArg (fun p : FibreLabel => p.2) h
        exact Prod.ext (e.symm.injective hfst) hsnd⟩
    apply hNo
    refine ⟨f.trans g,fun i => hf' i,?_⟩
    intro i
    change activePairing (e.symm (f (i,false)).1) (e.symm (f (i,true)).1) ≠ 0
    rw [← hform, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hp i
  have hproj : e '' activeProjections T = activeProjections T' := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨y,c⟩,hy,rfl⟩,rfl⟩
      exact ⟨(e y,c),by simpa [T'] using hy,rfl⟩
    · rintro ⟨⟨y,c⟩,hy,rfl⟩
      exact ⟨e.symm y,⟨(e.symm y,c),hy,rfl⟩,e.apply_symm_apply y⟩
  have ht : Submodule.span (ZMod 2) (activeProjections T') = ⊤ := by
    rw [← hproj]
    change Submodule.span (ZMod 2) (e.toLinearMap '' activeProjections T) = ⊤
    rw [← Submodule.map_span,hspan]
    apply top_unique
    intro x _
    exact Submodule.mem_map.mpr ⟨e.symm x,Submodule.mem_top,e.apply_symm_apply x⟩
  obtain ⟨z,hz⟩ := compatible_fibre_of_no_four_pairs_first hC' hNo' ht
  refine ⟨z.comp e.toLinearMap,fun x hx => ?_⟩
  have hx' : e x ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
  have hz' := hz (e x) hx'
  rw [hf x] at hz'
  exact hz'

end PauliTomography

#print axioms PauliTomography.compatible_fibre_of_no_four_pairs_first
#print axioms PauliTomography.compatible_fibre_of_no_four_pairs
