import FourteenDiamondRadius
import Mathlib.Analysis.Complex.Norm

open Finset

namespace PauliTomography
namespace FourteenDiamond

private theorem square_coordinate_squares (p : Fin 4 → ActiveAxis) (s : Fin 4 → ℝ)
    (h01 : p 0 = p 1) (h23 : p 2 = p 3) (h02 : p 0 ≠ p 2) :
    (∑ a : ActiveAxis, (∑ i : Fin 4, if p i = a then s i else 0)^2) =
      (s 0 + s 1)^2 + (s 2 + s 3)^2 := by
  classical
  let g (a : ActiveAxis) := (∑ i : Fin 4, if p i = a then s i else 0)^2
  have hsum : ∑ a ∈ ({p 0, p 2} : Finset ActiveAxis), g a = ∑ a, g a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [g, Fin.sum_univ_four, ← h01, ← h23, Ne.symm ha.1, Ne.symm ha.2]
  change (∑ a, g a) = _
  rw [← hsum, Finset.sum_insert (by simpa using h02), Finset.sum_singleton]
  simp [g, Fin.sum_univ_four, ← h01, ← h23, h02, Ne.symm h02]

private theorem abs_pair (a b : ℝ) (v w x : CentralThree) :
    |a * binaryWalsh v x + b * binaryWalsh w x| = |a + b * binaryWalsh (v + w) x| := by
  have h : binaryWalsh v x * (a * binaryWalsh v x + b * binaryWalsh w x) =
      a + b * binaryWalsh (v + w) x := by
    rw [binaryWalsh_add_frequency]
    linear_combination a * binaryWalsh_sq v x
  have hAbs : |binaryWalsh v x| = 1 := by
    rw [binaryWalsh_eq_dot, bitSign]
    split <;> simp
  rw [← h, abs_mul, hAbs, one_mul]

private theorem abs_walsh_pointwise_and_sum (a b : ℝ) (w : CentralThree) (hw : w ≠ 0) :
    let f (χ : CentralThree) := |a + b * binaryWalsh w χ|
    let A := max |a + b| |a - b|
    (∀ χ, f χ ≤ A) ∧ 4 * A ≤ ∑ χ, f χ := by
  classical
  let f (χ : CentralThree) := |a + b * binaryWalsh w χ|
  let A := max |a + b| |a - b|
  have h0 (χ : CentralThree) (hχ : (∑ i, w i * χ i) = 0) : f χ = |a + b| := by
    simp [f, binaryWalsh_eq_dot, bitSign, hχ]
  have h1 (χ : CentralThree) (hχ : (∑ i, w i * χ i) ≠ 0) : f χ = |a - b| := by
    simp [f, binaryWalsh_eq_dot, bitSign, hχ, sub_eq_add_neg]
  have hs :
      ((univ : Finset CentralThree).filter fun χ => (∑ i, w i * χ i) = 0).card = 4 ∧
      ((univ : Finset CentralThree).filter fun χ => (∑ i, w i * χ i) ≠ 0).card = 4 :=
    (show ∀ z : CentralThree, z ≠ 0 →
      ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 0).card = 4 ∧
      ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) ≠ 0).card = 4 by decide) w hw
  refine ⟨fun χ => ?_, ?_⟩
  · change f χ ≤ A
    by_cases hχ : (∑ i, w i * χ i) = 0
    · rw [h0 χ hχ]
      exact le_max_left _ _
    · rw [h1 χ hχ]
      exact le_max_right _ _
  · change 4 * A ≤ ∑ χ, f χ
    let Z := (univ : Finset CentralThree).filter fun χ => (∑ i, w i * χ i) = 0
    let O := (univ : Finset CentralThree).filter fun χ => (∑ i, w i * χ i) ≠ 0
    have hZ : ∑ χ ∈ Z, f χ = 4 * |a + b| := by
      rw [Finset.sum_congr rfl (fun χ hχ => h0 χ (mem_filter.mp hχ).2),
        sum_const, nsmul_eq_mul, hs.1]
      norm_num
    have hO : ∑ χ ∈ O, f χ = 4 * |a - b| := by
      rw [Finset.sum_congr rfl (fun χ hχ => h1 χ (mem_filter.mp hχ).2),
        sum_const, nsmul_eq_mul, hs.2]
      norm_num
    have hu : Z ∪ O = univ := by
      ext χ
      simp [Z, O, em]
    have hDis : Disjoint Z O := by
      rw [Finset.disjoint_left]
      exact fun χ hz ho => (mem_filter.mp ho).2 (mem_filter.mp hz).2
    rw [← hu, sum_union hDis, hZ, hO]
    rcases le_total |a + b| |a - b| with h | h
    · rw [show A = |a - b| from max_eq_right h]
      linarith [abs_nonneg (a + b)]
    · rw [show A = |a + b| from max_eq_left h]
      linarith [abs_nonneg (a - b)]

/-- The two doubled axes of a four-cycle have nonnegative radii and
total radius at least four times a shared positive upper bound. -/
theorem cycle_four_term_radius (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ)
    (z : Fin 4 → CentralThree) (h01 : p 0 = p 1) (h23 : p 2 = p 3) (h02 : p 0 ≠ p 2)
    (hz01 : z 0 ≠ z 1) (hz23 : z 2 ≠ z 3) (hc : c 0 ≠ 0) :
    let r χ := Real.sqrt (∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2)
    ∃ R : ℝ, 0 < R ∧ (∀ χ, r χ ≤ R) ∧ 4 * R ≤ ∑ χ, r χ := by
  classical
  let r χ := Real.sqrt (∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2)
  let v := z 0 + z 1
  let w := z 2 + z 3
  have hNe (u v : CentralThree) (h : u ≠ v) : u + v ≠ 0 := by
    intro hz
    apply h
    funext i
    exact (show ∀ x y : ZMod 2, x + y = 0 → x = y by decide) _ _ (congrFun hz i)
  let f (χ : CentralThree) := |c 0 + c 1 * binaryWalsh v χ|
  let g (χ : CentralThree) := |c 2 + c 3 * binaryWalsh w χ|
  let A := max |c 0 + c 1| |c 0 - c 1|
  let B := max |c 2 + c 3| |c 2 - c 3|
  let R := ‖(⟨A, B⟩ : ℂ)‖
  let u (χ : CentralThree) : ℂ := ⟨f χ, g χ⟩
  have hR : 0 < R := by
    apply norm_pos_iff.mpr
    intro hz
    have ha : A = 0 := congrArg Complex.re hz
    have ha₀ : |c 0 + c 1| = 0 := le_antisymm
      ((le_max_left _ _).trans ha.le) (abs_nonneg _)
    have ha₁ : |c 0 - c 1| = 0 := le_antisymm
      ((le_max_right _ _).trans ha.le) (abs_nonneg _)
    apply hc
    linarith [abs_eq_zero.mp ha₀, abs_eq_zero.mp ha₁]
  have hf : (∀ χ, f χ ≤ A) ∧ 4*A ≤ ∑ χ, f χ :=
    abs_walsh_pointwise_and_sum (c 0) (c 1) v (hNe _ _ hz01)
  have hg : (∀ χ, g χ ≤ B) ∧ 4*B ≤ ∑ χ, g χ :=
    abs_walsh_pointwise_and_sum (c 2) (c 3) w (hNe _ _ hz23)
  have hNorm (a b : ℝ) : ‖(⟨a,b⟩ : ℂ)‖ = Real.sqrt (a^2 + b^2) := by
    simp [Complex.norm_def, Complex.normSq_apply, sq]
  have hRep (χ : CentralThree) : r χ = ‖u χ‖ := by
    change Real.sqrt (∑ a : ActiveAxis, (∑ i : Fin 4,
      if p i = a then c i * binaryWalsh (z i) χ else 0)^2) = _
    rw [square_coordinate_squares p _ h01 h23 h02]
    change _ = ‖(⟨f χ,g χ⟩ : ℂ)‖
    rw [hNorm]
    unfold f g v w
    rw [← abs_pair, ← abs_pair, sq_abs, sq_abs]
  have hMono (a b a' b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ a') (hb' : b ≤ b') :
      ‖(⟨a,b⟩ : ℂ)‖ ≤ ‖(⟨a',b'⟩ : ℂ)‖ := by
    rw [hNorm, hNorm]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ a' + a by linarith),
      mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ b' + b by linarith)]
  refine ⟨R, hR, fun χ => (hRep χ).trans_le
    (hMono (f χ) (g χ) A B (abs_nonneg _) (abs_nonneg _) (hf.1 χ) (hg.1 χ)), ?_⟩
  have hs : (∑ χ, u χ) = (⟨∑ χ, f χ, ∑ χ, g χ⟩ : ℂ) := by
    apply Complex.ext
    · rw [Complex.re_sum]
    · rw [Complex.im_sum]
  have hFrom := hMono (4*A) (4*B) (∑ χ, f χ) (∑ χ, g χ)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _)))
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))) hf.2 hg.2
  have hScale : ‖(⟨4*A,4*B⟩ : ℂ)‖ = 4*R := by
    have hx : (⟨4*A,4*B⟩ : ℂ) = (4 : ℝ) • (⟨A,B⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [hx, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  rw [hScale, ← hs] at hFrom
  change 4 * R ≤ ∑ χ, r χ
  simp_rw [hRep]
  exact hFrom.trans (norm_sum_le _ _)

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.cycle_four_term_radius
