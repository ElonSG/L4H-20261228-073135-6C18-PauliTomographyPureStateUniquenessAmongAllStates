import RankEightTripleRadius

open Finset

namespace PauliTomography
namespace FourteenDiamond

def activeCoordinate (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ)
    (z : Fin 4 → CentralThree) (χ : CentralThree) (a : ActiveAxis) : ℝ :=
  ∑ i, if p i = a then c i * binaryWalsh (z i) χ else 0

private theorem coordinate_squares (p : Fin 4 → ActiveAxis) (s : Fin 4 → ℝ)
    (h01 : p 0 = p 1) (h02 : p 0 ≠ p 2) (h03 : p 0 ≠ p 3) (h23 : p 2 ≠ p 3) :
    (∑ a : ActiveAxis, (∑ i : Fin 4, if p i = a then s i else 0)^2) =
      (s 0 + s 1)^2 + (s 2)^2 + (s 3)^2 := by
  classical
  let g (a : ActiveAxis) := (∑ i : Fin 4, if p i = a then s i else 0)^2
  change (∑ a, g a) = _
  have hAll : (univ : Finset ActiveAxis) = {p 0, p 2, p 3} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem, h02, h03, h23]
  rw [hAll, Finset.sum_insert (by simpa using And.intro h02 h03),
    Finset.sum_insert (by simpa using h23), Finset.sum_singleton]
  unfold g
  simp [Fin.sum_univ_four, ← h01, h02, h03, h23, Ne.symm h02, Ne.symm h03, Ne.symm h23,
    add_assoc]

/-- For an active-axis diamond (one doubled axis and two singleton axes),
the squared Bloch radius is positive on all eight central characters and
has a maximum attained on at least four. -/
theorem diamond_four_term_radius (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ)
    (z : Fin 4 → CentralThree) (h01 : p 0 = p 1) (h02 : p 0 ≠ p 2)
    (h03 : p 0 ≠ p 3) (h23 : p 2 ≠ p 3) (hDistinct : z 0 ≠ z 1) (hc : c 2 ≠ 0) :
    let d χ := ∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2
    ∃ R : ℝ, 0 < R ∧ (∀ χ, 0 < d χ) ∧ (∀ χ, d χ ≤ R) ∧
      4 ≤ (univ.filter fun χ => d χ = R).card := by
  classical
  let d χ := ∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2
  let k := (c 0)^2 + (c 1)^2 + (c 2)^2 + (c 3)^2
  let w := z 0 + z 1
  have hw : w ≠ 0 := by
    intro h
    apply hDistinct
    funext i
    exact (show ∀ x y : ZMod 2, x + y = 0 → x = y by decide) _ _ (congrFun h i)
  have hSquares (χ : CentralThree) :
      d χ = (c 0 * binaryWalsh (z 0) χ + c 1 * binaryWalsh (z 1) χ)^2 + (c 2)^2 + (c 3)^2 := by
    change (∑ a : ActiveAxis, (∑ i, if p i = a then c i * binaryWalsh (z i) χ else 0)^2) = _
    rw [coordinate_squares p _ h01 h02 h03 h23]
    simp only [mul_pow, binaryWalsh_sq, mul_one]
  have hPos (χ : CentralThree) : 0 < d χ := by
    rw [hSquares]
    nlinarith [sq_pos_of_ne_zero hc,
      sq_nonneg (c 0 * binaryWalsh (z 0) χ + c 1 * binaryWalsh (z 1) χ), sq_nonneg (c 3)]
  have hForm (χ : CentralThree) : d χ = k + 2 * c 0 * c 1 * binaryWalsh w χ := by
    have h0 := binaryWalsh_sq (z 0) χ
    have h1 := binaryWalsh_sq (z 1) χ
    rw [hSquares]
    unfold k w
    rw [binaryWalsh_add_frequency]
    linear_combination (c 0)^2 * h0 + (c 1)^2 * h1
  have hSigns :
      ((univ : Finset CentralThree).filter fun χ => (∑ i, w i * χ i) = 0).card = 4 ∧
      ((univ : Finset CentralThree).filter fun χ => (∑ i, w i * χ i) = 1).card = 4 :=
    (show ∀ z : CentralThree, z ≠ 0 →
      ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 0).card = 4 ∧
      ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 1).card = 4 by decide) w hw
  let b := 2 * c 0 * c 1
  change ∃ R, 0 < R ∧ (∀ χ, 0 < d χ) ∧ (∀ χ, d χ ≤ R) ∧
    4 ≤ (univ.filter fun χ => d χ = R).card
  by_cases hb : 0 ≤ b
  · have hMax (χ : CentralThree) : d χ ≤ k + b := by
      rw [hForm, binaryWalsh_eq_dot]
      change k + b * _ ≤ k + b
      by_cases h : (∑ i, w i * χ i) = 0
      · simp [bitSign, h]
      · simp [bitSign, h]
        linarith
    refine ⟨k + b, (hPos 0).trans_le (hMax 0), hPos, hMax, ?_⟩
    rw [← hSigns.1]
    apply card_le_card
    intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [hForm, binaryWalsh_eq_dot, bitSign, ite_eq_left (mem_filter.mp hχ).2, mul_one]⟩
  · have hMax (χ : CentralThree) : d χ ≤ k - b := by
      rw [hForm, binaryWalsh_eq_dot]
      change k + b * _ ≤ k - b
      by_cases h : (∑ i, w i * χ i) = 0
      · simp [bitSign, h]
        linarith
      · simp [bitSign, h]
    refine ⟨k - b, (hPos 0).trans_le (hMax 0), hPos, hMax, ?_⟩
    rw [← hSigns.2]
    apply card_le_card
    intro χ hχ
    have h : (∑ i, w i * χ i) ≠ 0 := (mem_filter.mp hχ).2.trans_ne (by decide)
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [hForm, binaryWalsh_eq_dot, bitSign, ite_eq_right h, mul_neg, mul_one, sub_eq_add_neg]⟩

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.diamond_four_term_radius
