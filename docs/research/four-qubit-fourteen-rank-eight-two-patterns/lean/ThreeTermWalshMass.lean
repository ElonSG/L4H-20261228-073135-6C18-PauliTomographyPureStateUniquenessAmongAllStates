import RankEightPauliEntries
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset

namespace PauliTomography

private def walshDot (z x : CentralThree) : ZMod 2 := ∑ i, z i * x i

private theorem walshSign_abs (z x : CentralThree) : |binaryWalsh z x| = 1 := by
  rw [binaryWalsh_eq_dot, bitSign]
  split <;> simp

private theorem walshNormalizeThree (a b c : ℝ) (u v w x : CentralThree) :
    |a * binaryWalsh u x + b * binaryWalsh v x + c * binaryWalsh w x| =
      |a + b * binaryWalsh (u+v) x + c * binaryWalsh (u+w) x| := by
  have h : binaryWalsh u x * (a * binaryWalsh u x + b * binaryWalsh v x + c * binaryWalsh w x) =
      a + b * binaryWalsh (u+v) x + c * binaryWalsh (u+w) x := by
    rw [binaryWalsh_add_frequency, binaryWalsh_add_frequency]
    linear_combination a * binaryWalsh_sq u x
  rw [← h, abs_mul, walshSign_abs, one_mul]

private theorem char_sum_ne_zero {u v : CentralThree} (h : u ≠ v) : u + v ≠ 0 := by
  intro hz
  apply h
  funext i
  exact (show ∀ x y : ZMod 2, x+y=0 → x=y by decide) _ _ (congrFun hz i)

private theorem two_sign_count (u v : CentralThree) (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (s : ZMod 2 × ZMod 2) :
    ((univ : Finset CentralThree).filter fun x => (walshDot u x, walshDot v x) = s).card = 2 :=
  (show ∀ u v : CentralThree, u ≠ 0 → v ≠ 0 → u ≠ v → ∀ s : ZMod 2 × ZMod 2,
    ((univ : Finset CentralThree).filter fun x => (walshDot u x, walshDot v x) = s).card = 2 by
      decide +kernel) u v hu hv hne s

private theorem abs_signed_sum_le_other_three (a b c : ℝ) :
    |a+b+c| ≤ |a+b-c| + |a-b+c| + |a-b-c| := by
  have h : (a+b-c) + (a-b+c) + (-(a-b-c)) = a+b+c := by ring
  rw [← h]
  calc
    |(a+b-c) + (a-b+c) + (-(a-b-c))| ≤ |(a+b-c) + (a-b+c)| + |-(a-b-c)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg]
      exact add_le_add (abs_add_le (a+b-c) (a-b+c)) le_rfl

private def absoluteSigned (a b c : ℝ) (s : ZMod 2 × ZMod 2) : ℝ :=
  |a + b * bitSign s.1 + c * bitSign s.2|

private theorem absoluteSigned_four (a b c : ℝ) (p : ZMod 2 × ZMod 2) :
    2 * absoluteSigned a b c p ≤ ∑ s, absoluteSigned a b c s := by
  obtain ⟨x,y⟩ := p
  rw [Fintype.sum_prod_type]
  have hSum (f : ZMod 2 → ℝ) : (∑ z, f z) = f 0 + f 1 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv, Fin.sum_univ_two]
    rfl
  simp_rw [hSum]
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
  · simp [absoluteSigned, bitSign]
    have h := abs_signed_sum_le_other_three a b c
    simp only [sub_eq_add_neg] at h
    linarith only [h]
  · simp [absoluteSigned, bitSign]
    have h := abs_signed_sum_le_other_three a b (-c)
    simp only [sub_eq_add_neg, neg_neg] at h
    linarith only [h]
  · simp [absoluteSigned, bitSign]
    have h := abs_signed_sum_le_other_three a (-b) c
    simp only [sub_eq_add_neg, neg_neg] at h
    linarith only [h]
  · simp [absoluteSigned, bitSign]
    have h := abs_signed_sum_le_other_three a (-b) (-c)
    simp only [sub_eq_add_neg, neg_neg] at h
    linarith only [h]

/-- The sum of the absolute values of three distinct Walsh characters
with arbitrary real coefficients is at least four times any single
absolute value on the eight-point binary register. -/
theorem walsh_three_abs_mass (a b c : ℝ) (u v w : CentralThree)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (χ : CentralThree) :
    let f (x : CentralThree) :=
      |a * binaryWalsh u x + b * binaryWalsh v x + c * binaryWalsh w x|
    4 * f χ ≤ ∑ x, f x := by
  let g (x : CentralThree) := (walshDot (u+v) x, walshDot (u+w) x)
  have hNormal (x : CentralThree) :
      |a * binaryWalsh u x + b * binaryWalsh v x + c * binaryWalsh w x| =
        absoluteSigned a b c (g x) := by
    rw [walshNormalizeThree]
    simp [absoluteSigned, g, walshDot, binaryWalsh_eq_dot]
  have hDiff : u+v ≠ u+w := fun h => hvw (add_left_cancel h)
  have hCard (s : ZMod 2 × ZMod 2) :
      ((univ : Finset CentralThree).filter fun x => g x = s).card = 2 :=
    two_sign_count _ _ (char_sum_ne_zero huv) (char_sum_ne_zero huw) hDiff s
  have hSum : (∑ x, absoluteSigned a b c (g x)) = 2 * ∑ s, absoluteSigned a b c s := by
    rw [← Finset.sum_fiberwise' univ g (absoluteSigned a b c)]
    simp only [Finset.sum_const, nsmul_eq_mul, hCard, Nat.cast_ofNat, ← Finset.mul_sum]
  dsimp only
  simp_rw [hNormal]
  rw [hSum]
  linarith only [absoluteSigned_four a b c (g χ)]

private theorem spare_frequency (u v : CentralThree) : ∃ w : CentralThree, u ≠ w ∧ v ≠ w :=
  (show ∀ u v : CentralThree, ∃ w : CentralThree, u ≠ w ∧ v ≠ w by decide) u v

/-- The same weak mass bound holds for every sum supported on at most
three distinct frequencies. -/
theorem walsh_support_le_three_abs_mass {ι : Type*} [Fintype ι] (A : Finset ι)
    (c : ι → ℝ) (z : ι → CentralThree) (hA : A.card ≤ 3) (hz : Set.InjOn z (A : Set ι))
    (χ : CentralThree) :
    let f (x : CentralThree) := |∑ i ∈ A, c i * binaryWalsh (z i) x|
    4 * f χ ≤ ∑ x, f x := by
  classical
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by omega) with h | h | h | h
  · rw [Finset.card_eq_zero.mp h]
    simp
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    simp [abs_mul, walshSign_abs]
    change 4 * |c i| ≤ (Fintype.card CentralThree : ℝ) * |c i|
    rw [show Fintype.card CentralThree = 8 by decide]
    norm_num
    linarith [abs_nonneg (c i)]
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    have hz' : z i ≠ z j := fun h => hij (hz (by simp) (by simp) h)
    obtain ⟨w,hi,hj⟩ := spare_frequency (z i) (z j)
    simpa [hij] using walsh_three_abs_mass (c i) (c j) 0 (z i) (z j) w hz' hi hj χ
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp h
    have hi : z i ≠ z j := fun h => hij (hz (by simp) (by simp) h)
    have hj : z i ≠ z k := fun h => hik (hz (by simp) (by simp) h)
    have hk : z j ≠ z k := fun h => hjk (hz (by simp) (by simp) h)
    simpa [hij,hik,hjk,add_assoc] using walsh_three_abs_mass (c i) (c j) (c k) (z i) (z j) (z k)
      hi hj hk χ

end PauliTomography

#print axioms PauliTomography.walsh_support_le_three_abs_mass
