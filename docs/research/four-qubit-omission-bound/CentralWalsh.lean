import RankFourFiniteGraph
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace PauliTomography

/-- The Walsh character of a binary central frequency on a central block. -/
def centralCharacter (z χ : CentralTwo) : ℝ :=
  if z 0 * χ 0 + z 1 * χ 1 = 0 then 1 else -1

theorem centralCharacter_zero (z : CentralTwo) : centralCharacter z 0 = 1 := by
  simp [centralCharacter]

theorem centralCharacter_le_one (z χ : CentralTwo) : centralCharacter z χ ≤ 1 := by
  unfold centralCharacter
  split <;> norm_num

private theorem realSign_zmod_sum (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h0 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h0 a with rfl | rfl <;> rcases h0 b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]

theorem centralCharacter_add (z w χ : CentralTwo) :
    centralCharacter (z + w) χ = centralCharacter z χ * centralCharacter w χ := by
  unfold centralCharacter
  change (if (z 0 + w 0) * χ 0 + (z 1 + w 1) * χ 1 = 0 then (1 : ℝ) else -1) = _
  rw [show (z 0 + w 0) * χ 0 + (z 1 + w 1) * χ 1 =
    (z 0 * χ 0 + z 1 * χ 1) + (w 0 * χ 0 + w 1 * χ 1) by ring]
  exact realSign_zmod_sum _ _

private theorem sign_product_sum_eq (a b c d : ZMod 2) :
    (if a * 0 + b * 0 = 0 then (1 : ℝ) else -1) *
        (if c * 0 + d * 0 = 0 then (1 : ℝ) else -1) +
      (if a * 0 + b * 1 = 0 then (1 : ℝ) else -1) *
        (if c * 0 + d * 1 = 0 then (1 : ℝ) else -1) +
      (if a * 1 + b * 0 = 0 then (1 : ℝ) else -1) *
        (if c * 1 + d * 0 = 0 then (1 : ℝ) else -1) +
      (if a * 1 + b * 1 = 0 then (1 : ℝ) else -1) *
        (if c * 1 + d * 1 = 0 then (1 : ℝ) else -1) =
      if a = c ∧ b = d then 4 else 0 := by
  have h0 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h0 a with rfl | rfl <;> rcases h0 b with rfl | rfl <;>
    rcases h0 c with rfl | rfl <;> rcases h0 d with rfl | rfl <;>
    norm_num [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    <;> simp [show (2 : ZMod 2) = 0 by decide]
  norm_num

private def centralEquiv : CentralTwo ≃ ZMod 2 × ZMod 2 where
  toFun χ := (χ 0, χ 1)
  invFun ab := ![ab.1,ab.2]
  left_inv χ := by funext i; fin_cases i <;> rfl
  right_inv ab := by rfl

private theorem centralEquiv_symm_apply (ab : ZMod 2 × ZMod 2) :
    centralEquiv.symm ab = ![ab.1,ab.2] := rfl

private theorem two_value_sum (f : ZMod 2 → ℝ) : (∑ a, f a) = f 0 + f 1 := by
  change (∑ a : Fin 2, f a) = _
  exact Fin.sum_univ_two f

/-- Distinct two-bit Walsh frequencies are orthogonal, with squared norm four. -/
theorem central_character_orthogonality (z w : CentralTwo) :
    (∑ χ, centralCharacter z χ * centralCharacter w χ) =
      if z = w then 4 else 0 := by
  classical
  rw [← Equiv.sum_comp centralEquiv.symm]
  rw [Fintype.sum_prod_type]
  simp_rw [two_value_sum]
  have heq : z = w ↔ z 0 = w 0 ∧ z 1 = w 1 := by
    constructor
    · intro h
      subst w
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
  simp only [centralEquiv_symm_apply, centralCharacter, Matrix.cons_val_zero,
    Matrix.cons_val_one, heq, ← add_assoc]
  exact sign_product_sum_eq _ _ _ _

/-- The Walsh transform of a block coordinate recovers its frequency
coefficients up to normalization by the four central blocks. -/
theorem central_walsh_recover (b : CentralTwo → ℝ) (z : CentralTwo) :
    (∑ χ, centralCharacter z χ * ∑ w, b w * centralCharacter w χ) = 4 * b z := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (centralCharacter z _), ← Finset.mul_sum, central_character_orthogonality]
  rw [Finset.sum_eq_single z]
  · simp [mul_comm]
  · intro w _ h
    simp [Ne.symm h]
  · simp

/-- In the actual Walsh model, every missing coefficient is a vanishing
weighted sum over the four physical blocks. -/
theorem central_walsh_missing (b : CentralTwo → ℝ) (z : CentralTwo) (hb : b z = 0) :
    (∑ χ, centralCharacter z χ * ∑ w, b w * centralCharacter w χ) = 0 := by
  rw [central_walsh_recover, hb, mul_zero]

end PauliTomography

#print axioms PauliTomography.central_character_orthogonality
#print axioms PauliTomography.central_walsh_recover
#print axioms PauliTomography.central_walsh_missing
