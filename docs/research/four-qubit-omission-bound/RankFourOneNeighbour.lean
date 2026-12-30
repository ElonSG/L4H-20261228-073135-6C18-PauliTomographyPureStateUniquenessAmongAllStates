import RankFourCaseSelection
import Mathlib.Data.Fintype.EquivFin

open Finset

namespace PauliTomography

/-- The class of a direction in the two-dimensional quotient of the first
orthogonal hyperplane by its radical. -/
def activeColour (p : FibreLabel) : ZMod 2 × ZMod 2 := (p.1 2, p.1 3)

private theorem pair_of_distinct_colours (p q : FibreLabel)
    (hp : p.1 1 = 0) (hq : q.1 1 = 0)
    (hpC : activeColour p ≠ 0) (hqC : activeColour q ≠ 0)
    (hne : activeColour p ≠ activeColour q) :
    activePairing p.1 q.1 ≠ 0 := by
  have hb : ∀ a b c d : ZMod 2, (a,b) ≠ 0 → (c,d) ≠ 0 →
      (a,b) ≠ (c,d) → a*d+b*c ≠ 0 := by decide
  simpa only [activePairing, hp, hq, mul_zero, zero_mul, zero_add] using
    hb _ _ _ _ hpC hqC hne

private theorem colour_ne_of_tail_nonzero {p : FibreLabel}
    (h : p.1 2 ≠ 0 ∨ p.1 3 ≠ 0) : activeColour p ≠ 0 := by
  intro heq
  exact h.elim (fun h2 => h2 (congrArg Prod.fst heq)) (fun h3 => h3 (congrArg Prod.snd heq))

private theorem colour_eq_zero_iff (p : FibreLabel) :
    activeColour p = 0 ↔ p.1 2 = 0 ∧ p.1 3 = 0 := by
  constructor
  · intro heq
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨h2,h3⟩
    simp [activeColour, h2, h3]

private theorem same_colour_projection (p q : FibreLabel)
    (hp : p.1 1 = 0) (hq : q.1 1 = 0) (heq : activeColour p = activeColour q) :
    q.1 = p.1 ∨ q.1 = activeUnit 0 + p.1 := by
  have h2 : p.1 2 = q.1 2 := congrArg Prod.fst heq
  have h3 : p.1 3 = q.1 3 := congrArg Prod.snd heq
  have h0 := (show ∀ a b : ZMod 2, a = b ∨ a = 1 + b by decide) (q.1 0) (p.1 0)
  rcases h0 with h | h
  · left
    funext i
    fin_cases i <;> simp [h,hp,hq,h2,h3]
  · right
    funext i
    fin_cases i <;> simp [h,activeUnit,hp,hq,h2,h3]

private theorem zero_colour_projection (p : FibreLabel)
    (hp : p.1 1 = 0) (heq : activeColour p = 0) :
    p.1 = 0 ∨ p.1 = activeUnit 0 := by
  have hc := (colour_eq_zero_iff p).mp heq
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (p.1 0) with h | h
  · left
    funext i
    fin_cases i <;> simp [h,hp,hc.1,hc.2]
  · right
    funext i
    fin_cases i <;> simp [h,activeUnit,hp,hc.1,hc.2]

private theorem exists_second_colour {T : Set FibreLabel}
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (u : FibreLabel) (hunique : ∀ x ∈ T, (x : FibreLabel).1 1 ≠ 0 → x = u)
    (y : FibreLabel) (hy₁ : y.1 1 = 0) :
    ∃ z ∈ T, z.1 1 = 0 ∧ activeColour z ≠ 0 ∧ activeColour z ≠ activeColour y := by
  classical
  by_contra! h
  let f : Fin 3 → ActiveFour := ![activeUnit 0, y.1, u.1]
  have hle : Submodule.span (ZMod 2) (activeProjections T) ≤
      Submodule.span (ZMod 2) (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    by_cases hp : x.1 1 = 0
    · by_cases hcol : activeColour x = 0
      · rcases zero_colour_projection x hp hcol with he | he
        · rw [he]; exact Submodule.zero_mem _
        · rw [he]; exact Submodule.subset_span ⟨0,rfl⟩
      · rcases same_colour_projection y x hy₁ hp (h x hx hp hcol).symm with he | he
        · rw [he]; exact Submodule.subset_span ⟨1,rfl⟩
        · rw [he]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨0,rfl⟩)
            (Submodule.subset_span ⟨1,rfl⟩)
    · rw [hunique x hx hp]
      exact Submodule.subset_span ⟨2,rfl⟩
  have ht : ⊤ = Submodule.span (ZMod 2) (Set.range f) :=
    le_antisymm (hspan ▸ hle) le_top
  have hr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) ≤ 3 := by
    simpa [Set.finrank] using finrank_range_le_card f
  rw [← ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
  omega

private theorem no_perp_matching_two {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (u : FibreLabel) (hu : u ∈ T) (hu₁ : u.1 1 ≠ 0)
    (a b c d : FibreLabel) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (ha₁ : a.1 1 = 0) (hb₁ : b.1 1 = 0) (hc₁ : c.1 1 = 0) (hd₁ : d.1 1 = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hab : activePairing a.1 b.1 ≠ 0) (hcd : activePairing c.1 d.1 ≠ 0) : False := by
  let p : FibreLabel := (activeUnit 0, 0)
  have hp₁ : p.1 1 = 0 := by decide
  have huDiff (q : FibreLabel) (hq : q.1 1 = 0) : q ≠ u := fun h => hu₁ (h ▸ hq)
  have hpLeft (q r : FibreLabel) (hr₁ : r.1 1 = 0) (hqr : activePairing q.1 r.1 ≠ 0) :
      p ≠ q := by
    intro h
    apply hqr
    rw [← h]
    simp [p,activePairing,activeUnit,hr₁]
  have hpRight (q r : FibreLabel) (hq₁ : q.1 1 = 0) (hqr : activePairing q.1 r.1 ≠ 0) :
      p ≠ r := by
    intro h
    apply hqr
    rw [← h]
    simp [p,activePairing,activeUnit,hq₁]
  have hself {q : FibreLabel} : activePairing q.1 q.1 = 0 := by
    unfold activePairing
    rw [mul_comm (q.1 1) (q.1 0), mul_comm (q.1 3) (q.1 2),
      ← two_mul, add_assoc, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_mul, zero_add]
  apply hNo
  apply three_pairs_of_six_distinct p u a b c d
  · exact nodup_six_of_pairwise _ _ _ _ _ _
      (huDiff p hp₁) (hpLeft a b hb₁ hab) (hpRight a b ha₁ hab)
      (hpLeft c d hd₁ hcd) (hpRight c d hc₁ hcd)
      (huDiff a ha₁).symm (huDiff b hb₁).symm (huDiff c hc₁).symm (huDiff d hd₁).symm
      (fun h => hab (h ▸ hself)) hac had hbc hbd (fun h => hcd (h ▸ hself))
  · exact complete_first_labels hC _
  · exact hu
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · simpa [p,activePairing,activeUnit] using hu₁
  · exact hab
  · exact hcd

private theorem activeBasis_of_colour_cover {T : Set FibreLabel}
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (y z u : FibreLabel)
    (hcover : ∀ x ∈ T, (x : FibreLabel).1 ∈
      Submodule.span (ZMod 2) (Set.range (![activeUnit 0,y.1,z.1,u.1] : Fin 4 → ActiveFour))) :
    ∃ B : Module.Basis (Fin 4) (ZMod 2) ActiveFour,
      B 0 = activeUnit 0 ∧ B 1 = y.1 ∧ B 2 = z.1 ∧ B 3 = u.1 := by
  let l : Fin 4 → ActiveFour := ![activeUnit 0,y.1,z.1,u.1]
  have hle : ⊤ ≤ Submodule.span (ZMod 2) (Set.range l) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hcover x hx
  let B := basisOfTopLeSpanOfCardEqFinrank l hle (by
    rw [Module.finrank_pi, Fintype.card_fin])
  have hB (i : Fin 4) : B i = l i := by simp [B]
  exact ⟨B,hB 0,hB 1,hB 2,hB 3⟩

private theorem singletonLabelFibre {T : Set FibreLabel} (p : FibreLabel) (hp : p ∈ T)
    (huniq : ∀ q ∈ T, (q : FibreLabel).1 = p.1 → q = p) :
    fibre T p.1 = {p.2} := by
  ext c
  rw [mem_fibre, Finset.mem_singleton]
  constructor
  · intro h
    exact congrArg Prod.snd (huniq (p.1,c) h rfl)
  · rintro rfl
    exact hp

private theorem third_colour_projection (y z w : FibreLabel)
    (hy : y.1 1 = 0) (hz : z.1 1 = 0) (hw : w.1 1 = 0)
    (hY : activeColour y ≠ 0) (hZ : activeColour z ≠ 0) (hW : activeColour w ≠ 0)
    (hyz : activeColour y ≠ activeColour z) (hyw : activeColour y ≠ activeColour w)
    (hzw : activeColour z ≠ activeColour w) :
    ∃ ε : ZMod 2, w.1 = y.1 + z.1 + ε • activeUnit 0 := by
  have hfinite : ∀ a b c d e f : ZMod 2, (a,b) ≠ 0 → (c,d) ≠ 0 → (e,f) ≠ 0 →
      (a,b) ≠ (c,d) → (a,b) ≠ (e,f) → (c,d) ≠ (e,f) →
      e = a + c ∧ f = b + d := by decide
  obtain ⟨h2,h3⟩ := hfinite _ _ _ _ _ _ hY hZ hW hyz hyw hzw
  refine ⟨w.1 0 - (y.1 0 + z.1 0), ?_⟩
  funext i
  fin_cases i <;> simp [activeUnit,hy,hz,hw,h2,h3]

private theorem no_fourth_nonzero_colour (y z w q : FibreLabel)
    (hY : activeColour y ≠ 0) (hZ : activeColour z ≠ 0) (hW : activeColour w ≠ 0)
    (hyz : activeColour y ≠ activeColour z) (hyw : activeColour y ≠ activeColour w)
    (hzw : activeColour z ≠ activeColour w) :
    activeColour q = 0 ∨ activeColour q = activeColour y ∨
      activeColour q = activeColour z ∨ activeColour q = activeColour w := by
  let f : Fin 4 → ZMod 2 × ZMod 2 := ![0,activeColour y,activeColour z,activeColour w]
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hY, Ne.symm hZ, Ne.symm hW,
      Ne.symm hyz, Ne.symm hyw, Ne.symm hzw]
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  obtain ⟨i, hi⟩ := hbij.2 (activeColour q)
  fin_cases i <;> simp_all [f]

private theorem one_colour_unique_of_other_two {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (u : FibreLabel) (hu : u ∈ T) (hu₁ : u.1 1 ≠ 0)
    (y z w : FibreLabel) (hy : y ∈ T) (hz : z ∈ T) (hw : w ∈ T)
    (hy₁ : y.1 1 = 0) (hz₁ : z.1 1 = 0) (hw₁ : w.1 1 = 0)
    (hY : activeColour y ≠ 0) (hZ : activeColour z ≠ 0) (hW : activeColour w ≠ 0)
    (hyz : activeColour y ≠ activeColour z) (hyw : activeColour y ≠ activeColour w)
    (hzw : activeColour z ≠ activeColour w)
    (x : FibreLabel) (hx : x ∈ T) (hx₁ : x.1 1 = 0)
    (hcol : activeColour x = activeColour y) : x = y := by
  by_contra hne
  have hdiff {p q : FibreLabel} (h : activeColour p ≠ activeColour q) : p ≠ q :=
    fun he => h (congrArg activeColour he)
  apply no_perp_matching_two hC hNo u hu hu₁ y z x w hy hz hx hw hy₁ hz₁ hx₁ hw₁
  · exact Ne.symm hne
  · exact hdiff hyw
  · exact hdiff (by rw [hcol]; exact hyz.symm)
  · exact hdiff hzw
  · exact pair_of_distinct_colours y z hy₁ hz₁ hY hZ hyz
  · exact pair_of_distinct_colours x w hx₁ hw₁ (by rwa [hcol]) hW (by rwa [hcol])

private theorem two_colours_have_singleton {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (u : FibreLabel) (hu : u ∈ T) (hu₁ : u.1 1 ≠ 0)
    (y z : FibreLabel) (hy : y ∈ T) (hz : z ∈ T)
    (hy₁ : y.1 1 = 0) (hz₁ : z.1 1 = 0)
    (hY : activeColour y ≠ 0) (hZ : activeColour z ≠ 0) (hyz : activeColour y ≠ activeColour z) :
    (∀ x ∈ T, (x : FibreLabel).1 1 = 0 → activeColour x = activeColour y → x = y) ∨
      (∀ x ∈ T, (x : FibreLabel).1 1 = 0 → activeColour x = activeColour z → x = z) := by
  by_contra! h
  obtain ⟨p,hp,hp₁,hpC,hpy⟩ := h.1
  obtain ⟨q,hq,hq₁,hqC,hqz⟩ := h.2
  have hdiff {a b : FibreLabel} (h : activeColour a ≠ activeColour b) : a ≠ b :=
    fun he => h (congrArg activeColour he)
  apply no_perp_matching_two hC hNo u hu hu₁ y z p q hy hz hp hq hy₁ hz₁ hp₁ hq₁
  · exact hpy.symm
  · exact hdiff (by rwa [hqC])
  · exact hdiff (by rw [hpC]; exact hyz.symm)
  · exact hqz.symm
  · exact pair_of_distinct_colours y z hy₁ hz₁ hY hZ hyz
  · exact pair_of_distinct_colours p q hp₁ hq₁ (by rwa [hpC]) (by rwa [hqC]) (by rwa [hpC,hqC])

/-- In the unique-neighbour case the projection space forces either two
nonzero colour classes with one singleton, or three singleton classes. -/
theorem compatible_fibre_of_one_neighbour_label {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (u : FibreLabel) (hu : u ∈ T) (hu₁ : u.1 1 ≠ 0)
    (hunique : ∀ x ∈ T, (x : FibreLabel).1 1 ≠ 0 → x = u) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  obtain ⟨y,hy,hy₁,hy'⟩ := exists_tail_nonzero_in_perp hspan u u
    (fun x hx hn => Or.inl (hunique x hx hn))
  have hY := colour_ne_of_tail_nonzero hy'
  obtain ⟨z,hz,hz₁,hZ,hzy⟩ := exists_second_colour hspan u hunique y hy₁
  have hyz := hzy.symm
  by_cases hthird : ∃ w ∈ T, (w : FibreLabel).1 1 = 0 ∧ activeColour w ≠ 0 ∧
      activeColour w ≠ activeColour y ∧ activeColour w ≠ activeColour z
  · obtain ⟨w,hw,hw₁,hW,hwy,hwz⟩ := hthird
    obtain ⟨ε,hε⟩ := third_colour_projection y z w hy₁ hz₁ hw₁ hY hZ hW hyz hwy.symm hwz.symm
    have hYonly (x : FibreLabel) (hx : x ∈ T) (hx₁ : x.1 1 = 0)
        (hxy : activeColour x = activeColour y) : x = y :=
      one_colour_unique_of_other_two hC hNo u hu hu₁ y z w hy hz hw hy₁ hz₁ hw₁
        hY hZ hW hyz hwy.symm hwz.symm x hx hx₁ hxy
    have hZonly (x : FibreLabel) (hx : x ∈ T) (hx₁ : x.1 1 = 0)
        (hxz : activeColour x = activeColour z) : x = z :=
      one_colour_unique_of_other_two hC hNo u hu hu₁ z y w hz hy hw hz₁ hy₁ hw₁
        hZ hY hW hzy hwz.symm hwy.symm x hx hx₁ hxz
    have hWonly (x : FibreLabel) (hx : x ∈ T) (hx₁ : x.1 1 = 0)
        (hxw : activeColour x = activeColour w) : x = w :=
      one_colour_unique_of_other_two hC hNo u hu hu₁ w y z hw hy hz hw₁ hy₁ hz₁
        hW hY hZ hwy hwz hyz x hx hx₁ hxw
    have hcover (x : FibreLabel) (hx : x ∈ T) :
        x.1 = 0 ∨ x.1 = activeUnit 0 ∨ x = y ∨ x = z ∨ x = u ∨ x = w := by
      by_cases hx₁ : x.1 1 = 0
      · rcases no_fourth_nonzero_colour y z w x hY hZ hW hyz hwy.symm hwz.symm with h | h | h | h
        · rcases zero_colour_projection x hx₁ h with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (Or.inl (hYonly x hx hx₁ h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hZonly x hx hx₁ h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hWonly x hx hx₁ h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hunique x hx hx₁)))))
    obtain ⟨B,hB0,hB1,hB2,hB3⟩ := activeBasis_of_colour_cover hspan y z u (by
      intro x hx
      rcases hcover x hx with he | he | rfl | rfl | rfl | rfl
      · rw [he]; exact Submodule.zero_mem _
      · rw [he]; exact Submodule.subset_span ⟨0,rfl⟩
      · exact Submodule.subset_span ⟨1,rfl⟩
      · exact Submodule.subset_span ⟨2,rfl⟩
      · exact Submodule.subset_span ⟨3,rfl⟩
      · rw [hε]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨1,rfl⟩)
          (Submodule.subset_span ⟨2,rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)))
    have hfc : Fintype.card CentralTwo = 4 := by simp [CentralTwo]
    refine compatible_fibre_selection_one_neighbour_three_colours B (fibre T) hfc (hB0 ▸ hC)
      y.2 z.2 u.2 w.2 ?_ ?_ ?_ ε ?_ ?_
    · rw [hB1]
      exact singletonLabelFibre y hy (fun x hx he => hYonly x hx
        (by rw [he,hy₁]) (by simp [activeColour,he]))
    · rw [hB2]
      exact singletonLabelFibre z hz (fun x hx he => hZonly x hx
        (by rw [he,hz₁]) (by simp [activeColour,he]))
    · rw [hB3]
      exact singletonLabelFibre u hu (fun x hx he => hunique x hx (by rwa [he]))
    · rw [hB0,hB1,hB2,← hε]
      exact singletonLabelFibre w hw (fun x hx he => hWonly x hx
        (by rw [he,hw₁]) (by simp [activeColour,he]))
    · intro x hx hFx
      obtain ⟨c,hc⟩ := hFx
      rcases hcover (x,c) (mem_fibre.mp hc) with h | h | h | h | h | h
      · exact (hx h).elim
      · exact Or.inl ⟨0,h.trans hB0.symm⟩
      · exact Or.inl ⟨1,(congrArg Prod.fst h).trans hB1.symm⟩
      · exact Or.inl ⟨2,(congrArg Prod.fst h).trans hB2.symm⟩
      · exact Or.inl ⟨3,(congrArg Prod.fst h).trans hB3.symm⟩
      · exact Or.inr ((congrArg Prod.fst h).trans (by rwa [hB0,hB1,hB2]))
  · push Not at hthird
    have hcol (x : FibreLabel) (hx : x ∈ T) (hx₁ : x.1 1 = 0) :
        activeColour x = 0 ∨ activeColour x = activeColour y ∨ activeColour x = activeColour z := by
      by_contra! hv
      exact hv.2.2 (hthird x hx hx₁ hv.1 hv.2.1)
    have select (y z : FibreLabel)
        (hy₁ : y.1 1 = 0)
        (hzonly : ∀ x ∈ T, (x : FibreLabel).1 1 = 0 → activeColour x = activeColour z → x = z)
        (hc : ∀ x ∈ T, (x : FibreLabel).1 1 = 0 →
          activeColour x = 0 ∨ activeColour x = activeColour y ∨ activeColour x = activeColour z) :
        ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
      have hcover (x : FibreLabel) (hx : x ∈ T) :
          x.1 = 0 ∨ x.1 = activeUnit 0 ∨ x.1 = y.1 ∨
            x.1 = activeUnit 0 + y.1 ∨ x = z ∨ x = u := by
        by_cases hx₁ : x.1 1 = 0
        · rcases hc x hx hx₁ with he | he | he
          · rcases zero_colour_projection x hx₁ he with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rcases same_colour_projection y x hy₁ hx₁ he.symm with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hzonly x hx hx₁ he)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hunique x hx hx₁)))))
      obtain ⟨B,hB0,hB1,hB2,hB3⟩ := activeBasis_of_colour_cover hspan y z u (by
        intro x hx
        rcases hcover x hx with he | he | he | he | rfl | rfl
        · rw [he]; exact Submodule.zero_mem _
        · rw [he]; exact Submodule.subset_span ⟨0,rfl⟩
        · rw [he]; exact Submodule.subset_span ⟨1,rfl⟩
        · rw [he]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨0,rfl⟩) (Submodule.subset_span ⟨1,rfl⟩)
        · exact Submodule.subset_span ⟨2,rfl⟩
        · exact Submodule.subset_span ⟨3,rfl⟩)
      apply compatible_fibre_selection_one_neighbour_two_colours B (fibre T) (hB0 ▸ hC)
      intro x hx hFx
      obtain ⟨c,hc⟩ := hFx
      rcases hcover (x,c) (mem_fibre.mp hc) with h | h | h | h | h | h
      · exact (hx h).elim
      · exact Or.inl (h.trans hB0.symm)
      · exact Or.inr (Or.inl (h.trans hB1.symm))
      · exact Or.inr (Or.inr (Or.inl (by rwa [hB0,hB1])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((congrArg Prod.fst h).trans hB2.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((congrArg Prod.fst h).trans hB3.symm))))
    rcases two_colours_have_singleton hC hNo u hu hu₁ y z hy hz hy₁ hz₁ hY hZ hyz with hyS | hzS
    · apply select z y hz₁ hyS
      intro x hx hx₁
      rcases hcol x hx hx₁ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact select y z hy₁ hzS hcol

theorem compatible_fibre_of_rank_four_support {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  obtain ⟨u, hu, hu₁⟩ := activeProjection_spans_iff_not_all_first_perp hspan
  by_cases ht : ∃ v ∈ T, (v : FibreLabel).1 1 ≠ 0 ∧ v ≠ u
  · obtain ⟨v,hv,hv₁,hvu⟩ := ht
    exact compatible_fibre_of_two_neighbour_labels hC hNo hspan u v hu hv hvu.symm hu₁ hv₁
  · push Not at ht
    exact compatible_fibre_of_one_neighbour_label hC hNo hspan u hu hu₁ ht

end PauliTomography

#print axioms PauliTomography.compatible_fibre_of_one_neighbour_label
#print axioms PauliTomography.compatible_fibre_of_rank_four_support
