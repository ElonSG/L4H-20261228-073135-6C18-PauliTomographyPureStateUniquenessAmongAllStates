import RankEightPauliEntries
import Mathlib.Analysis.Real.Sqrt

open Finset

namespace PauliTomography

abbrev ActiveAxis := Fin 3

def tripleAxisCoefficient (p : Fin 3 → ActiveAxis) (c : Fin 3 → ℝ) (z : Fin 3 → CentralThree)
    (χ : CentralThree) (a : ActiveAxis) : ℝ :=
  ∑ i, if p i = a then c i * binaryWalsh (z i) χ else 0

private theorem three_coordinate_squares (p : Fin 3 → ActiveAxis) (s : Fin 3 → ℝ) :
    (∑ k : ActiveAxis, (∑ i : Fin 3, if p i = k then s i else 0)^2) =
      s 0^2 + s 1^2 + s 2^2 +
      (if p 0 = p 1 then 2 * s 0 * s 1 else 0) +
      (if p 0 = p 2 then 2 * s 0 * s 2 else 0) +
      (if p 1 = p 2 then 2 * s 1 * s 2 else 0) := by
  have h (i : Fin 3) : p i = 0 ∨ p i = 1 ∨ p i = 2 :=
    (show ∀ k : ActiveAxis, k = 0 ∨ k = 1 ∨ k = 2 by decide) (p i)
  have hsum (f : Fin 3 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := by
    simp [Fin.sum_univ_succ]
    abel
  rw [hsum]
  simp_rw [show ∀ k : Fin 3, (∑ i : Fin 3, if p i = k then s i else 0) =
    (if p 0 = k then s 0 else 0) + (if p 1 = k then s 1 else 0) + (if p 2 = k then s 2 else 0)
      from fun k => hsum _]
  rcases h 0 with h0 | h0 | h0 <;> rcases h 1 with h1 | h1 | h1 <;>
    rcases h 2 with h2 | h2 | h2 <;>
    rw [h0,h1,h2] <;> norm_num <;> ring

private theorem walsh_sign_multiplicity (z : CentralThree) (hz : z ≠ 0) :
    ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 0).card = 4 ∧
    ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 1).card = 4 := by
  exact (show ∀ z : CentralThree, z ≠ 0 →
    ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 0).card = 4 ∧
    ((univ : Finset CentralThree).filter fun χ => (∑ i, z i * χ i) = 1).card = 4 by decide) z hz

private theorem walsh_mul_frequency (z w χ : CentralThree) :
    binaryWalsh z χ * binaryWalsh w χ = binaryWalsh (z+w) χ :=
  (binaryWalsh_add_frequency z w χ).symm

private theorem p_not_all_eq_pattern (p : Fin 3 → ActiveAxis)
    (h : ∃ i j, p i ≠ p j) :
    (p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2) ∨
    (p 0 = p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2) ∨
    (p 0 = p 2 ∧ p 0 ≠ p 1 ∧ p 1 ≠ p 2) ∨
    (p 1 = p 2 ∧ p 0 ≠ p 1 ∧ p 0 ≠ p 2) := by
  exact (show ∀ p : Fin 3 → ActiveAxis, (∃ i j, p i ≠ p j) →
    (p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2) ∨
    (p 0 = p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2) ∨
    (p 0 = p 2 ∧ p 0 ≠ p 1 ∧ p 1 ≠ p 2) ∨
    (p 1 = p 2 ∧ p 0 ≠ p 1 ∧ p 0 ≠ p 2) by decide) p h

private theorem some_singleton_axis (p : Fin 3 → ActiveAxis) (h : ∃ i j, p i ≠ p j) :
    ∃ i, ∀ j, p j = p i → j = i := by
  exact (show ∀ p : Fin 3 → ActiveAxis, (∃ i j, p i ≠ p j) →
      ∃ i, ∀ j, p j = p i → j = i by decide) p h

private theorem r_positive (p : Fin 3 → ActiveAxis) (c : Fin 3 → ℝ) (z : Fin 3 → CentralThree)
    (hc : ∀ i, c i ≠ 0) (hp : ∃ i j, p i ≠ p j) (χ : CentralThree) :
    0 < ∑ a, (tripleAxisCoefficient p c z χ a)^2 := by
  classical
  obtain ⟨i,hi⟩ := some_singleton_axis p hp
  have hf : tripleAxisCoefficient p c z χ (p i) = c i * binaryWalsh (z i) χ := by
    unfold tripleAxisCoefficient
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hn : p j ≠ p i := fun h => hj (hi j h)
      rw [ite_eq_right hn]
    · simp
  have hj : 0 < (tripleAxisCoefficient p c z χ (p i))^2 := by
    rw [hf,mul_pow,binaryWalsh_sq,mul_one]
    exact sq_pos_of_ne_zero (hc i)
  exact hj.trans_le (Finset.single_le_sum (f := fun a => (tripleAxisCoefficient p c z χ a)^2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ _))

private theorem maximum_of_two_walsh_values (r : CentralThree → ℝ)
    (z : CentralThree) (hz : z ≠ 0) (a b : ℝ)
    (h : ∀ χ, r χ = a+b*binaryWalsh z χ) :
    ∃ R, (∀ χ, r χ ≤ R) ∧ 4 ≤ (univ.filter fun χ => r χ = R).card := by
  classical
  obtain ⟨h0,h1⟩ := walsh_sign_multiplicity z hz
  by_cases hh : a+b ≥ a-b
  · refine ⟨a+b,?_,?_⟩
    · intro χ
      rw [h,binaryWalsh_eq_dot]
      by_cases hb : (∑ i, z i * χ i) = 0 <;> simp [bitSign,hb]
      linarith
    · rw [← h0]
      apply Finset.card_le_card
      intro χ hχ
      have hd := (Finset.mem_filter.mp hχ).2
      exact Finset.mem_filter.mpr ⟨mem_univ _,by rw [h,binaryWalsh_eq_dot,bitSign,ite_eq_left hd,mul_one]⟩
  · refine ⟨a-b,?_,?_⟩
    · intro χ
      rw [h,binaryWalsh_eq_dot]
      by_cases hb : (∑ i, z i * χ i) = 0 <;> simp [bitSign,hb]
      linarith
    · rw [← h1]
      apply Finset.card_le_card
      intro χ hχ
      have hd := (Finset.mem_filter.mp hχ).2
      exact Finset.mem_filter.mpr ⟨mem_univ _,by
        rw [h,binaryWalsh_eq_dot,bitSign,ite_eq_right (hd ▸ (by decide : (1 : ZMod 2) ≠ 0))]
        ring⟩

/-- A three-term active Pauli combination from a connected path or
triangle has positive block radii, with the largest radius realized
on at least four of the eight central characters. -/
theorem rank_eight_triple_radius (p : Fin 3 → ActiveAxis) (c : Fin 3 → ℝ)
    (z : Fin 3 → CentralThree) (hc : ∀ i, c i ≠ 0) (hp : ∃ i j, p i ≠ p j)
    (hInj : Function.Injective (fun i => (p i,z i))) :
    let D (χ : CentralThree) := ∑ a, (tripleAxisCoefficient p c z χ a)^2
    ∃ R : ℝ, 0 < R ∧ (∀ χ, 0 < D χ) ∧ (∀ χ, D χ ≤ R) ∧
      4 ≤ (univ.filter fun χ => D χ = R).card := by
  classical
  let D (χ : CentralThree) := ∑ a, (tripleAxisCoefficient p c z χ a)^2
  let C := c 0^2 + c 1^2 + c 2^2
  have hForm (χ : CentralThree) : D χ =
      C + (if p 0 = p 1 then 2 * c 0 * c 1 * binaryWalsh (z 0 + z 1) χ else 0) +
      (if p 0 = p 2 then 2 * c 0 * c 2 * binaryWalsh (z 0 + z 2) χ else 0) +
      (if p 1 = p 2 then 2 * c 1 * c 2 * binaryWalsh (z 1 + z 2) χ else 0) := by
    unfold D tripleAxisCoefficient C
    rw [three_coordinate_squares]
    simp_rw [mul_pow,binaryWalsh_sq,mul_one,← walsh_mul_frequency]
    split <;> split <;> split <;> ring
  have hN (i j : Fin 3) (hi : i ≠ j) (h : p i = p j) : z i + z j ≠ 0 := by
    intro he
    have hz : z i = z j := by
      funext k
      have e := congrFun he k
      exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ e
    exact hi (hInj (Prod.ext h hz))
  have hR : ∃ R, (∀ χ, D χ ≤ R) ∧ 4 ≤ (univ.filter fun χ => D χ = R).card := by
    rcases p_not_all_eq_pattern p hp with ⟨h01,h02,h12⟩ | ⟨h01,h02,h12⟩ |
      ⟨h02,h01,h12⟩ | ⟨h12,h01,h02⟩
    · have he (χ : CentralThree) : D χ = C := by
        rw [hForm,ite_eq_right h01,ite_eq_right h02,ite_eq_right h12]
        ring
      exact ⟨C,fun χ => (he χ).le,by simp [he,CentralThree,CentralBits]⟩
    · refine maximum_of_two_walsh_values D _ (hN 0 1 (by decide) h01) C (2*c 0*c 1) ?_
      intro χ; rw [hForm,ite_eq_left h01,ite_eq_right h02,ite_eq_right h12]; ring
    · refine maximum_of_two_walsh_values D _ (hN 0 2 (by decide) h02) C (2*c 0*c 2) ?_
      intro χ; rw [hForm,ite_eq_right h01,ite_eq_left h02,ite_eq_right h12]; ring
    · refine maximum_of_two_walsh_values D _ (hN 1 2 (by decide) h12) C (2*c 1*c 2) ?_
      intro χ; rw [hForm,ite_eq_right h01,ite_eq_right h02,ite_eq_left h12]; ring
  obtain ⟨R,hR,hCount⟩ := hR
  exact ⟨R,(r_positive p c z hc hp 0).trans_le (hR 0),r_positive p c z hc hp,hR,hCount⟩

end PauliTomography

#print axioms PauliTomography.rank_eight_triple_radius
