import FrozenSymplecticLabels

open Finset

namespace PauliTomography

abbrev CentralBits (r : ℕ) := Fin r → ZMod 2

def bitSign (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- The real Walsh character of arbitrary binary central length. -/
def binaryWalsh {r : ℕ} (z χ : CentralBits r) : ℝ :=
  ∏ i, bitSign (z i * χ i)

theorem binaryWalsh_zero_block {r : ℕ} (z : CentralBits r) : binaryWalsh z 0 = 1 := by
  simp [binaryWalsh,bitSign]

theorem binaryWalsh_zero_frequency {r : ℕ} (χ : CentralBits r) : binaryWalsh 0 χ = 1 := by
  simp [binaryWalsh,bitSign]

theorem binaryWalsh_sq {r : ℕ} (z χ : CentralBits r) : binaryWalsh z χ ^ 2 = 1 := by
  have hs (x : ZMod 2) : bitSign x ^ 2 = 1 := by unfold bitSign; split <;> norm_num
  unfold binaryWalsh
  rw [← Finset.prod_pow]
  simp [hs]

theorem binaryWalsh_le_one {r : ℕ} (z χ : CentralBits r) : binaryWalsh z χ ≤ 1 := by
  nlinarith [binaryWalsh_sq z χ]

private theorem bitSign_add (a b : ZMod 2) : bitSign (a+b) = bitSign a * bitSign b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [bitSign,show (1 : ZMod 2) ≠ 0 by decide,show (1 : ZMod 2)+1=0 by decide]

theorem binaryWalsh_add_frequency {r : ℕ} (z w χ : CentralBits r) :
    binaryWalsh (z+w) χ = binaryWalsh z χ * binaryWalsh w χ := by
  simp only [binaryWalsh, Pi.add_apply, add_mul, bitSign_add, Finset.prod_mul_distrib]

theorem binaryWalsh_add_block {r : ℕ} (z χ ψ : CentralBits r) :
    binaryWalsh z (χ+ψ) = binaryWalsh z χ * binaryWalsh z ψ := by
  simp only [binaryWalsh, Pi.add_apply, mul_add, bitSign_add, Finset.prod_mul_distrib]

private theorem bitSign_pair (a b : ZMod 2) :
    (∑ u : ZMod 2, bitSign (a*u) * bitSign (b*u)) = if a=b then 2 else 0 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv]
  rw [Fin.sum_univ_two]
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [bitSign, show (1 : ZMod 2) ≠ 0 by decide,
      show (ZMod.finEquiv 2) 0 = 0 by rfl, show (ZMod.finEquiv 2) 1 = 1 by rfl]

theorem binaryWalsh_orthogonal {r : ℕ} (z w : CentralBits r) :
    (∑ χ, binaryWalsh z χ * binaryWalsh w χ) = if z=w then (2 : ℝ)^r else 0 := by
  classical
  unfold binaryWalsh
  simp only [← Finset.prod_mul_distrib]
  have h := (Fintype.prod_sum (fun (i : Fin r) (u : ZMod 2) =>
    bitSign (z i*u) * bitSign (w i*u))).symm
  rw [h]
  simp_rw [bitSign_pair]
  rw [Fintype.prod_ite_zero]
  simp only [← funext_iff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem binaryWalsh_recover {r : ℕ} (b : CentralBits r → ℝ) (z : CentralBits r) :
    (∑ χ, binaryWalsh z χ * ∑ w, b w * binaryWalsh w χ) = (2 : ℝ)^r * b z := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (binaryWalsh z _), ← Finset.mul_sum, binaryWalsh_orthogonal]
  rw [Finset.sum_eq_single z]
  · simp [mul_comm]
  · intro w _ hne
    simp [Ne.symm hne]
  · simp

end PauliTomography

#print axioms PauliTomography.binaryWalsh_recover
