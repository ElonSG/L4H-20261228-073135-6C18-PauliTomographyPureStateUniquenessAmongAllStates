import FourteenStarGraph
import FourteenSquareGraph
import Mathlib.Data.Fintype.Perm

open Finset

namespace PauliTomography
namespace FourteenDiamond

private theorem four_axis_shapes (p : Fin 4 → ActiveAxis) (h : ∃ i j, p i ≠ p j) :
    ∃ e : Equiv.Perm (Fin 4),
      let a := p ∘ e
      (a 0 = a 1 ∧ a 0 ≠ a 2 ∧ a 0 ≠ a 3 ∧ a 2 ≠ a 3) ∨
      (a 0 = a 1 ∧ a 0 = a 2 ∧ a 0 ≠ a 3) ∨
      (a 0 = a 1 ∧ a 2 = a 3 ∧ a 0 ≠ a 2) := by
  exact (show ∀ p : Fin 4 → ActiveAxis, (∃ i j, p i ≠ p j) → ∃ e : Equiv.Perm (Fin 4),
      let a := p ∘ e
      (a 0 = a 1 ∧ a 0 ≠ a 2 ∧ a 0 ≠ a 3 ∧ a 2 ≠ a 3) ∨
      (a 0 = a 1 ∧ a 0 = a 2 ∧ a 0 ≠ a 3) ∨
      (a 0 = a 1 ∧ a 2 = a 3 ∧ a 0 ≠ a 2) by
    decide +kernel) p h

private theorem activeCoordinate_permute (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ)
    (z : Fin 4 → CentralThree) (e : Equiv.Perm (Fin 4)) (χ : CentralThree) (a : ActiveAxis) :
    activeCoordinate (p ∘ e) (c ∘ e) (z ∘ e) χ a = activeCoordinate p c z χ a :=
  Equiv.sum_comp e (fun i => if p i = a then c i * binaryWalsh (z i) χ else 0)

/-- Every nonuniform distribution of four labels on the three active
axes satisfies the coupled-block radius bound. -/
theorem four_block_radius_bound (edge : Fin 4 → Fin 4 → Prop) (hEdge : ∃ i j, edge i j) :
    FourBlockRadiusBound edge := by
  classical
  intro p c z hPair hInj hc
  obtain ⟨i,j,hij⟩ := hEdge
  obtain ⟨e,hPat⟩ := four_axis_shapes p ⟨i,j,(hPair i j).mpr hij⟩
  let a := p ∘ e
  let b := c ∘ e
  let w := z ∘ e
  have hDistinct (i j : Fin 4) (hij : i ≠ j) (he : a i = a j) : w i ≠ w j := by
    intro hz
    exact hij (e.injective (hInj (Prod.ext he hz)))
  have hPos (i : Fin 4) : b i ≠ 0 := hc (e i)
  let r χ := Real.sqrt (∑ a' : ActiveAxis, (activeCoordinate a b w χ a')^2)
  have hBound : ∃ R : ℝ, 0 < R ∧ (∀ χ, r χ ≤ R) ∧ 4 * R ≤ ∑ χ, r χ := by
    rcases hPat with ⟨h01,h02,h03,h23⟩ | ⟨h01,h02,h03⟩ | ⟨h01,h23,h02⟩
    · obtain ⟨R,hR,_,hMax,hMost⟩ := diamond_four_term_radius a b w h01 h02 h03 h23
        (hDistinct 0 1 (by decide) h01) (hPos 2)
      let I := univ.filter fun χ : CentralThree => ∑ a', (activeCoordinate a b w χ a')^2 = R
      refine ⟨Real.sqrt R, Real.sqrt_pos.mpr hR, fun χ => Real.sqrt_le_sqrt (hMax χ), ?_⟩
      have hSum : (∑ χ ∈ I, r χ) = I.card * Real.sqrt R := by
        rw [Finset.sum_congr rfl (fun χ hχ => congrArg Real.sqrt (Finset.mem_filter.mp hχ).2),
          sum_const, nsmul_eq_mul]
      calc
        4 * Real.sqrt R ≤ I.card * Real.sqrt R :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hMost) (Real.sqrt_nonneg _)
        _ = (∑ χ ∈ I, r χ) := hSum.symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Real.sqrt_nonneg _)
    · obtain ⟨R,hR,_,hMax,hMass⟩ := star_four_term_radius a b w h01 h02 h03
        (hDistinct 0 1 (by decide) h01) (hDistinct 0 2 (by decide) h02)
        (hDistinct 1 2 (by decide) (h01.symm.trans h02)) (hPos 3)
      exact ⟨R,hR,hMax,hMass.le⟩
    · exact cycle_four_term_radius a b w h01 h23 h02
        (hDistinct 0 1 (by decide) h01) (hDistinct 2 3 (by decide) h23) (hPos 0)
  simpa only [r, a, b, w, activeCoordinate_permute] using hBound

/-- Any induced four-vertex graph with no isolated vertex alongside
seven singletons excludes rank-eight fourteen-omission separation. -/
theorem fourteen_rank_eight_uda_of_induced_four_without_isolates {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (D : Set (omittedLabels S))
    (hSeven : (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 7)
    (q : Fin 4 ↪ (Dᶜ : Set (omittedLabels S)))
    (hNeighbor : ∀ i, ∃ j, ((fourteenOmissionGraph S).induce Dᶜ).Adj (q i) (q j)) :
    pauliUDA S := by
  let edge (i j : Fin 4) := ((fourteenOmissionGraph S).induce Dᶜ).Adj (q i) (q j)
  obtain ⟨j,hj⟩ := hNeighbor 0
  exact fourteen_rank_eight_uda_of_induced_four hUDP hCard hRank D hSeven q edge
    (fun _ _ => Iff.rfl) hNeighbor (four_block_radius_bound edge ⟨0,j,hj⟩)

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.fourteen_rank_eight_uda_of_induced_four_without_isolates
