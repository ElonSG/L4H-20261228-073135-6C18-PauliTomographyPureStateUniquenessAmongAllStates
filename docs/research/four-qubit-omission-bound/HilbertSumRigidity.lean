import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset

namespace PauliTomography

/-- If a lower bound for the norm of a finite vector sum equals the sum of
the individual upper bounds, all norms saturate and each vector is the
corresponding nonnegative proportion of the sum. -/
theorem proportional_of_norm_sum_saturation
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (s : ι → ℝ)
    (v₀ : E) (s₀ c : ℝ)
    (h₀ : 0 < s₀) (hc : 0 < c)
    (hvsum : ∑ i, v i = v₀) (hssum : ∑ i, s i = s₀)
    (hlo : c * s₀ ≤ ‖v₀‖) (hhi : ∀ i, ‖v i‖ ≤ c * s i) :
    ‖v₀‖ = c * s₀ ∧ ∀ i, ‖v i‖ = c * s i ∧ v i = (s i / s₀) • v₀ := by
  classical
  have htotal : (∑ i, c * s i) = c * s₀ := by rw [← Finset.mul_sum, hssum]
  have hmiddle : ‖v₀‖ ≤ ∑ i, ‖v i‖ := by rw [← hvsum]; exact norm_sum_le _ _
  have hbounds : (∑ i, ‖v i‖) ≤ c * s₀ :=
    (Finset.sum_le_sum (fun i _ => hhi i)).trans_eq htotal
  have hEq0 : ‖v₀‖ = c * s₀ := (hmiddle.trans hbounds).antisymm hlo
  have hEqsum : (∑ i, ‖v i‖) = c * s₀ := hbounds.antisymm (hlo.trans hmiddle)
  have hnorm (i : ι) : ‖v i‖ = c * s i := by
    have hnonneg (j : ι) : 0 ≤ c * s j - ‖v j‖ := sub_nonneg.mpr (hhi j)
    have hzero : ∑ j, (c * s j - ‖v j‖) = 0 := by rw [sum_sub_distrib, htotal, hEqsum, sub_self]
    exact (sub_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hzero i (mem_univ i))).symm
  refine ⟨hEq0, fun i => ⟨hnorm i, ?_⟩⟩
  let t := (univ : Finset ι).erase i
  let r := ∑ j ∈ t, v j
  have hsum : r + v i = v₀ := (sum_erase_add _ _ (mem_univ i)).trans hvsum
  have hnormsum : (∑ j ∈ t, ‖v j‖) + ‖v i‖ = ‖v₀‖ :=
    (sum_erase_add _ _ (mem_univ i)).trans (hEqsum.trans hEq0.symm)
  have hub : ‖r‖ ≤ ∑ j ∈ t, ‖v j‖ := norm_sum_le _ _
  have htriangle : ‖r + v i‖ = ‖r‖ + ‖v i‖ := by
    apply le_antisymm (norm_add_le _ _)
    rw [hsum, ← hnormsum]
    have hlow : (∑ j ∈ t, ‖v j‖) ≤ ‖r‖ := by
      have h := norm_add_le r (v i)
      rw [hsum, ← hnormsum] at h
      linarith
    linarith [hub]
  have hcol := norm_add_eq_iff_real.mp htriangle
  have hscale : ‖v₀‖ • v i = ‖v i‖ • v₀ := by
    rw [← hsum, htriangle, add_smul, smul_add, hcol]
  rw [hEq0, hnorm] at hscale
  calc
    v i = (1 / (c * s₀)) • ((c * s₀) • v i) := by
      rw [smul_smul, one_div_mul_cancel (mul_ne_zero hc.ne' h₀.ne'), one_smul]
    _ = (s i / s₀) • v₀ := by
      rw [hscale, smul_smul]
      congr 1
      field_simp

end PauliTomography

#print axioms PauliTomography.proportional_of_norm_sum_saturation
