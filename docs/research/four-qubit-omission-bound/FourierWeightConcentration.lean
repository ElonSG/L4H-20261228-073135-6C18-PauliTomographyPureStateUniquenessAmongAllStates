import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

namespace PauliTomography

/-- A convex average of real numbers bounded above by one can equal one
only if each positive-weight entry equals one. All such entries can be
used simultaneously for any collection of averaging constraints. -/
theorem exists_point_mass_preserving_sign_constraints
    {ι κ : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hnorm : ∑ i, a i = 1) (sign : ι → κ → ℝ) (hsign : ∀ i c, sign i c ≤ 1)
    (havg : ∀ c, ∑ i, a i * sign i c = 1) :
    ∃ i, 0 < a i ∧ ∀ c, sign i c = 1 := by
  classical
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => ha j)).mp
    (show 0 < ∑ i, a i by rw [hnorm]; exact zero_lt_one)
  refine ⟨i, hi, fun c => ?_⟩
  have hzero : ∑ j, a j * (1 - sign j c) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hnorm, havg, sub_self]
  have hnonneg (j : ι) : 0 ≤ a j * (1 - sign j c) :=
    mul_nonneg (ha j) (sub_nonneg.mpr (hsign j c))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp
    hzero i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')).symm

/-- A common positive-weight block preserves every missing Fourier coefficient
when the other blocks are removed and its weight is replaced by one. The real
coordinate (b) includes the scalar coordinate when that coefficient is checked. -/
theorem exists_point_mass_preserving_missing_coefficients
    {ι κ : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hnorm : ∑ i, a i = 1) (sign : ι → κ → ℝ) (hsign : ∀ i c, sign i c ≤ 1)
    (b : κ → ℝ) (hvanish : ∀ c, b c - ∑ i, a i * sign i c * b c = 0) :
    ∃ i, 0 < a i ∧ ∀ c, b c - sign i c * b c = 0 := by
  classical
  let K := {c : κ // b c ≠ 0}
  have hK (c : K) : ∑ i, a i * sign i c.val = 1 := by
    have h := hvanish c.val
    rw [← Finset.sum_mul] at h
    conv at h => lhs; lhs; rw [← one_mul (b c.val)]
    rw [← sub_mul] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right c.property)).symm
  obtain ⟨i, hi, hs⟩ := exists_point_mass_preserving_sign_constraints
    a ha hnorm (fun i (c : K) => sign i c.val) (fun i c => hsign i c.val) hK
  refine ⟨i, hi, fun c => ?_⟩
  by_cases hc : b c = 0
  · simp [hc]
  · simp [hs ⟨c,hc⟩]

end PauliTomography

#print axioms PauliTomography.exists_point_mass_preserving_sign_constraints
#print axioms PauliTomography.exists_point_mass_preserving_missing_coefficients
