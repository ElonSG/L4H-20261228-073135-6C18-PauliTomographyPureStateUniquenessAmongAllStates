import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset

namespace PauliTomography

/-- Radius of a two-dimensional Hermitian block with off-diagonal
magnitude u and diagonal difference 2t. -/
noncomputable def threeWalshBlockRadius (u t : ℝ) : ℝ :=
  ‖(⟨u,t⟩ : ℂ)‖

private theorem threeWalshBlockRadius_neg (u t : ℝ) :
    threeWalshBlockRadius u (-t) = threeWalshBlockRadius u t := by
  simp only [threeWalshBlockRadius,Complex.norm_def,Complex.normSq_apply,neg_mul_neg]

/-- Among four signed sums of three binary Walsh terms, every block
radius is strictly smaller than the sum of the other three whenever
the within-block shift is nonzero. -/
theorem threeWalshBlockRadius_lt_other_three (u a b c : ℝ) (hu : u ≠ 0) :
    threeWalshBlockRadius u (a+b+c) <
    threeWalshBlockRadius u (a+b-c) + threeWalshBlockRadius u (a-b+c) +
      threeWalshBlockRadius u (a-b-c) := by
  let A : ℂ := ⟨u,a+b-c⟩
  let B : ℂ := ⟨u,a-b+c⟩
  let C : ℂ := ⟨u,-(a-b-c)⟩
  have hAB : A+B+C = (⟨3*u,a+b+c⟩ : ℂ) := by
    apply Complex.ext <;>
      simp only [A,B,C,Complex.add_re,Complex.add_im] <;> ring
  have hUpper : ‖A+B+C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
    (norm_add_le (A+B) C).trans (add_le_add_left (norm_add_le A B) ‖C‖)
  have hLower : threeWalshBlockRadius u (a+b+c) < ‖A+B+C‖ := by
    rw [hAB,threeWalshBlockRadius]
    simp only [Complex.norm_def,Complex.normSq_apply]
    apply Real.sqrt_lt_sqrt
    · nlinarith [sq_nonneg u,sq_nonneg (a+b+c)]
    · nlinarith [sq_pos_of_ne_zero hu]
  have hC : ‖C‖ = threeWalshBlockRadius u (a-b-c) :=
    threeWalshBlockRadius_neg u _
  exact hLower.trans_le (hC ▸ hUpper)

noncomputable def threeWalshBlockRadii (u a b c : ℝ) : List ℝ :=
  [threeWalshBlockRadius u (a+b+c),threeWalshBlockRadius u (a+b-c),
    threeWalshBlockRadius u (a-b+c),threeWalshBlockRadius u (a-b-c)]

/-- If each of the four sign patterns appears twice, the total radius
is strictly greater than four times any radius in that collection. -/
theorem threeWalshBlockRadii_total_gt_four (u a b c R : ℝ) (hu : u ≠ 0)
    (hR : R ∈ threeWalshBlockRadii u a b c) :
    4*R < 2 * (threeWalshBlockRadii u a b c).sum := by
  simp only [threeWalshBlockRadii,List.mem_cons,List.not_mem_nil,or_false] at hR
  simp only [threeWalshBlockRadii,List.sum_cons,List.sum_nil,add_zero]
  rcases hR with rfl | rfl | rfl | rfl
  · linarith [threeWalshBlockRadius_lt_other_three u a b c hu]
  · have h := threeWalshBlockRadius_lt_other_three u a b (-c) hu
    simp only [sub_eq_add_neg,neg_neg] at h ⊢
    linarith
  · have h := threeWalshBlockRadius_lt_other_three u a (-b) c hu
    simp only [sub_eq_add_neg,neg_neg] at h ⊢
    linarith
  · have h := threeWalshBlockRadius_lt_other_three u a (-b) (-c) hu
    simp only [sub_eq_add_neg,neg_neg] at h ⊢
    linarith

/-- A two-exception trace budget given total radius strictly larger
than four times the maximum. -/
theorem block_trace_budget_of_total_radius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r t : ι → ℝ) (P : Finset ι) (R : ℝ)
    (hR : 0 ≤ R) (hMax : ∀ i, r i ≤ R)
    (hMass : 4*R < ∑ i, r i) (hP : P.card ≤ 2)
    (hT : ∀ i, t i ≤ r i) (hNeg : ∀ i ∉ P, t i ≤ -r i) :
    (∑ i, t i) < 0 := by
  have hPart (f : ι → ℝ) := Finset.sum_sdiff (f := f) (Finset.subset_univ P)
  have hTop := Finset.sum_le_sum (s := P) (fun i _ => hMax i)
  rw [Finset.sum_const,nsmul_eq_mul] at hTop
  have hCard : (P.card : ℝ) ≤ 2 := by exact_mod_cast hP
  have hCap := hTop.trans (mul_le_mul_of_nonneg_right hCard hR)
  have hAllowed := Finset.sum_le_sum (s := P) (fun i _ => hT i)
  have hOther := Finset.sum_le_sum (s := univ \ P)
    (fun i hi => hNeg i (Finset.mem_sdiff.mp hi).2)
  rw [Finset.sum_neg_distrib] at hOther
  linarith [hPart r,hPart t]

end PauliTomography

#print axioms PauliTomography.threeWalshBlockRadii_total_gt_four
#print axioms PauliTomography.block_trace_budget_of_total_radius
