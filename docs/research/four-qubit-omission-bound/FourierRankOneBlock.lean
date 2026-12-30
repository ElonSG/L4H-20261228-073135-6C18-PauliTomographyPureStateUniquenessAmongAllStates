import FourierWeightConcentration
import RankOneBlockProportions

open Matrix
open scoped ComplexOrder

namespace PauliTomography

/-- When conjugated negative blocks sum to the positive rank-one block,
one block can replace their sum while preserving every specified linear
coefficient equation. -/
theorem exists_rank_one_block_preserving_coefficients
    {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : κ → Matrix ι ι ℂ) (hA : ∀ i, (A i).PosSemidef)
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP₁ : P.rank = 1) (hsum : ∑ i, A i = P)
    (L : η → Matrix ι ι ℂ →ₗ[ℝ] ℝ)
    (sign : κ → η → ℝ) (hsign : ∀ i c, sign i c ≤ 1)
    (hvanish : ∀ c, L c P - ∑ i, sign i c * L c (A i) = 0) :
    ∃ (i : κ) (t : ℝ), 0 < t ∧ A i = (t : ℂ) • P ∧
      ∀ c, L c P - sign i c * L c P = 0 := by
  obtain ⟨a, ha, ha₁, hmat⟩ := exists_weights_of_psd_sum_rank_one A hA hP hP₁ hsum
  have hfit (c : η) : L c P - ∑ i, a i * sign i c * L c P = 0 := by
    have h := hvanish c
    have hlin (i : κ) : L c (A i) = a i * L c P := by
      rw [hmat]
      change L c (a i • P) = _
      rw [map_smul, smul_eq_mul]
    simp_rw [hlin] at h
    simpa only [mul_left_comm, mul_comm, mul_assoc] using h
  obtain ⟨i, hi, hs⟩ := exists_point_mass_preserving_missing_coefficients
    a ha ha₁ sign hsign (fun c => L c P) hfit
  exact ⟨i,a i,hi,hmat i,hs⟩

end PauliTomography

#print axioms PauliTomography.exists_rank_one_block_preserving_coefficients
