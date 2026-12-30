import RankFourTwoNeighbours
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Fintype.Pi

open Finset

namespace PauliTomography

def activeProjections (T : Set FibreLabel) : Set ActiveFour :=
  Prod.fst '' T

theorem activeProjection_spans_iff_not_all_first_perp {T : Set FibreLabel}
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤) :
    ∃ u ∈ T, (u : FibreLabel).1 1 ≠ 0 := by
  classical
  by_contra! h
  let L : ActiveFour →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 1
  have hle : Submodule.span (ZMod 2) (activeProjections T) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  have h1 : activeUnit 1 ∈ L.ker := hle (by rw [hspan]; trivial)
  have hbad : (1 : ZMod 2) = 0 := by
    change activeUnit 1 1 = 0 at h1
    simp [activeUnit] at h1
  exact one_ne_zero hbad

private theorem neighbour_pair_exhausted {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (u v : FibreLabel) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (hu₁ : u.1 1 ≠ 0) (hv₁ : v.1 1 ≠ 0)
    (x : FibreLabel) (hx : x ∈ T) (hx₁ : x.1 1 ≠ 0) :
    x = u ∨ x = v := by
  by_contra! h
  apply no_three_neighbour_labels hC hNo
  refine ⟨⟨![u,v,x], three_embedding_of_distinct u v x huv h.1.symm h.2.symm⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp_all
  · intro i
    fin_cases i <;> simp_all

theorem tail_of_commuting_in_perp (y z : ActiveFour)
    (hy : y 1 = 0) (hz : z 1 = 0) (hy' : y 2 ≠ 0 ∨ y 3 ≠ 0)
    (hc : activePairing y z = 0) :
    z = 0 ∨ z = activeUnit 0 ∨ z = y ∨ z = activeUnit 0 + y := by
  have htail : ∀ (b c e f : ZMod 2), (b ≠ 0 ∨ c ≠ 0) → b * f + c * e = 0 →
      (e = 0 ∧ f = 0) ∨ (e = b ∧ f = c) := by decide
  have hey : y = ![y 0, 0, y 2, y 3] := by
    funext i
    fin_cases i <;> simp [hy]
  have hez : z = ![z 0, 0, z 2, z 3] := by
    funext i
    fin_cases i <;> simp [hz]
  have htt : y 2 * z 3 + y 3 * z 2 = 0 := by
    simpa only [activePairing, hy, hz, mul_zero, zero_mul, zero_add] using hc
  have hd : z 0 = 0 ∨ z 0 = 1 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
  rcases htail _ _ _ _ hy' htt with ⟨h2,h3⟩ | ⟨h2,h3⟩
  · rcases hd with h0 | h0
    · exact Or.inl (by rw [hez]; ext i; fin_cases i <;> simp [h0,h2,h3])
    · exact Or.inr (Or.inl (by rw [hez]; ext i; fin_cases i <;> simp [activeUnit,h0,h2,h3]))
  · have hb : z 0 = y 0 ∨ z 0 = 1 + y 0 := by
      have hb' : ∀ a b : ZMod 2, a = b ∨ a = 1 + b := by decide
      exact hb' _ _
    rcases hb with hb | hb
    · exact Or.inr (Or.inr (Or.inl (by rw [hez, hey]; ext i; fin_cases i <;> simp [hb,h2,h3])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hez, hey]; ext i; fin_cases i <;> simp [activeUnit,hb,h2,h3])))

theorem exists_tail_nonzero_in_perp {T : Set FibreLabel}
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (u v : FibreLabel)
    (hcover : ∀ x ∈ T, (x : FibreLabel).1 1 ≠ 0 → x = u ∨ x = v) :
    ∃ y ∈ T, (y : FibreLabel).1 1 = 0 ∧ (y.1 2 ≠ 0 ∨ y.1 3 ≠ 0) := by
  classical
  by_contra! h
  let f : Fin 3 → ActiveFour := ![activeUnit 0, u.1, v.1]
  have hle : Submodule.span (ZMod 2) (activeProjections T) ≤
      Submodule.span (ZMod 2) (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    by_cases h1 : x.1 1 = 0
    · have htail := h x hx h1
      have hcoord : x.1 = x.1 0 • activeUnit 0 := by
        funext i
        fin_cases i <;> simp [activeUnit, h1, htail.1, htail.2]
      rw [hcoord]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rcases hcover x hx h1 with rfl | rfl
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
  have ht : ⊤ = Submodule.span (ZMod 2) (Set.range f) :=
    le_antisymm (hspan ▸ hle) le_top
  have hr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) ≤ 3 := by
    simpa [Set.finrank] using finrank_range_le_card f
  rw [← ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
  omega

/-- The raw two-neighbour fibre graph yields the linear missing-frequency
choice, with spanning of the active projection as a separate premise. -/
theorem compatible_fibre_of_two_neighbour_labels {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (u v : FibreLabel) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (hu₁ : u.1 1 ≠ 0) (hv₁ : v.1 1 ≠ 0) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  have hnear := neighbour_pair_exhausted hC hNo u v hu hv huv hu₁ hv₁
  obtain ⟨y, hy, hy₁, hytail⟩ := exists_tail_nonzero_in_perp hspan u v hnear
  let l : Fin 4 → ActiveFour := ![activeUnit 0, y.1, u.1, v.1]
  have hcover (x : FibreLabel) (hx : x ∈ T) :
      x.1 = 0 ∨ (∃ i : Fin 4, x.1 = l i) ∨ x.1 = l 0 + l 1 := by
    by_cases hx₁ : x.1 1 = 0
    · have hc := commute_in_first_perp_of_two_neighbours hC hNo u v hu hv huv hu₁ hv₁
        y x hy hx hy₁ hx₁
      rcases tail_of_commuting_in_perp y.1 x.1 hy₁ hx₁ hytail hc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨0, h⟩)
      · exact Or.inr (Or.inl ⟨1, h⟩)
      · exact Or.inr (Or.inr h)
    · rcases hnear x hx hx₁ with rfl | rfl
      · exact Or.inr (Or.inl ⟨2, rfl⟩)
      · exact Or.inr (Or.inl ⟨3, rfl⟩)
  have hle : ⊤ ≤ Submodule.span (ZMod 2) (Set.range l) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    rcases hcover x hx with h | ⟨i, h⟩ | h
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i, h.symm⟩
    · rw [h]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.subset_span ⟨1, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank l hle (by
    rw [Module.finrank_pi, Fintype.card_fin])
  have hB (i : Fin 4) : B i = l i := by simp [B]
  apply compatible_fibre_selection_two_neighbours B (fibre T)
  · simpa [hB, l] using hC
  · intro x hx hFx
    obtain ⟨c, hc⟩ := hFx
    rcases hcover (x,c) (mem_fibre.mp hc) with h | ⟨i, hi⟩ | h
    · exact (hx h).elim
    · exact Or.inl ⟨i, hi.trans (hB i).symm⟩
    · exact Or.inr (by simpa only [hB] using h)

end PauliTomography

#print axioms PauliTomography.compatible_fibre_of_two_neighbour_labels
