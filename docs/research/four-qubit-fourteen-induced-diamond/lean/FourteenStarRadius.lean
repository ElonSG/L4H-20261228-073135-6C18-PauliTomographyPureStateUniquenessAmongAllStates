import FourteenDiamondRadius
import FourteenWalshSignCoverage

open Finset

namespace PauliTomography
namespace FourteenDiamond

private theorem star_coordinate_squares (p : Fin 4 → ActiveAxis) (s : Fin 4 → ℝ)
    (h01 : p 0 = p 1) (h02 : p 0 = p 2) (h03 : p 0 ≠ p 3) :
    (∑ a : ActiveAxis, (∑ i : Fin 4, if p i = a then s i else 0)^2) =
      (s 0 + s 1 + s 2)^2 + (s 3)^2 := by
  classical
  let g (a : ActiveAxis) := (∑ i : Fin 4, if p i = a then s i else 0)^2
  have hsum : ∑ a ∈ ({p 0, p 3} : Finset ActiveAxis), g a = ∑ a, g a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [g, Fin.sum_univ_four, ← h01, ← h02, Ne.symm ha.1, Ne.symm ha.2]
  change (∑ a, g a) = _
  rw [← hsum, Finset.sum_insert (by simpa using h03), Finset.sum_singleton]
  simp [g, Fin.sum_univ_four, ← h01, ← h02, h03, Ne.symm h03]

/-- For the star with three labels on one active axis and one label on
another, the sum of the eight block radii is greater than four times their
maximum. The singleton coefficient and the three distinct Walsh characters
give the hypotheses of the earlier three-Walsh radius theorem. -/
theorem star_four_term_radius (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ)
    (z : Fin 4 → CentralThree) (h01 : p 0 = p 1) (h02 : p 0 = p 2) (h03 : p 0 ≠ p 3)
    (hz01 : z 0 ≠ z 1) (hz02 : z 0 ≠ z 2) (hz12 : z 1 ≠ z 2) (hc : c 3 ≠ 0) :
    let r χ := Real.sqrt (∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2)
    ∃ R : ℝ, 0 < R ∧ (∀ χ, 0 < r χ) ∧ (∀ χ, r χ ≤ R) ∧ 4 * R < ∑ χ, r χ := by
  classical
  let r χ := Real.sqrt (∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2)
  have hRep (χ : CentralThree) : r χ = threeWalshBlockRadius (c 3)
      (c 0 * binaryWalsh (z 0) χ + c 1 * binaryWalsh (z 1) χ + c 2 * binaryWalsh (z 2) χ) := by
    unfold r activeCoordinate
    rw [star_coordinate_squares p _ h01 h02 h03, mul_pow, binaryWalsh_sq, mul_one]
    simp only [threeWalshBlockRadius, Complex.norm_def, Complex.normSq_apply]
    congr 1
    ring
  have hPos (χ : CentralThree) : 0 < r χ := by
    rw [hRep]
    apply norm_pos_iff.mpr
    intro h
    exact hc (congrArg Complex.re h)
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (univ : Finset CentralThree) r univ_nonempty
  refine ⟨r m, hPos m, hPos, fun χ => hm χ (mem_univ χ), ?_⟩
  change 4 * r m < ∑ χ, r χ
  simp_rw [hRep]
  exact walshThreeRadius_mass (c 3) (c 0) (c 1) (c 2)
    (z 0) (z 1) (z 2) hz01 hz02 hz12 hc m

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.star_four_term_radius
