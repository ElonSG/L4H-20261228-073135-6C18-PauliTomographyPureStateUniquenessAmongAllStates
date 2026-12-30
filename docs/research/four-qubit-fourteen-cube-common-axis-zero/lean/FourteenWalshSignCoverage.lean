import FourteenThreeWalshRadius
import RankEightPauliEntries

open Finset

namespace PauliTomography

private def walshCoordinateDot (z χ : CentralThree) : ZMod 2 := ∑ i, z i * χ i

private theorem walshTwoSigns_count (v w : CentralThree) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (s : ZMod 2 × ZMod 2) :
    ((univ : Finset CentralThree).filter fun χ => (walshCoordinateDot v χ,walshCoordinateDot w χ) = s).card = 2 := by
  exact (show ∀ v w : CentralThree, v ≠ 0 → w ≠ 0 → v ≠ w → ∀ s : ZMod 2 × ZMod 2,
    ((univ : Finset CentralThree).filter fun χ => (walshCoordinateDot v χ,walshCoordinateDot w χ) = s).card = 2 by
      decide +kernel) v w hv hw hvw s

private noncomputable def signedRadius (u a b c : ℝ) (s : ZMod 2 × ZMod 2) : ℝ :=
  threeWalshBlockRadius u (a+b*bitSign s.1+c*bitSign s.2)

private theorem signedRadius_sum (u a b c : ℝ) :
    (∑ s : ZMod 2 × ZMod 2, signedRadius u a b c s) = (threeWalshBlockRadii u a b c).sum := by
  rw [Fintype.sum_prod_type]
  have hSum (f : ZMod 2 → ℝ) : (∑ z, f z) = f 0 + f 1 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv,Fin.sum_univ_two]
    rfl
  simp_rw [hSum]
  have hZero : bitSign 0 = 1 := by simp [bitSign]
  have hOne : bitSign 1 = -1 := by simp [bitSign]
  simp only [signedRadius,threeWalshBlockRadii,List.sum_cons,List.sum_nil,add_zero,
    hZero,hOne,mul_one,mul_neg_one,sub_eq_add_neg]
  ring

private theorem signedRadius_mem (u a b c : ℝ) (s : ZMod 2 × ZMod 2) :
    signedRadius u a b c s ∈ threeWalshBlockRadii u a b c := by
  obtain ⟨x,y⟩ := s
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [signedRadius,threeWalshBlockRadii,bitSign,show (1 : ZMod 2) ≠ 0 by decide,sub_eq_add_neg]

private theorem walshThreeRadius_relative (u a b c : ℝ) (z₀ z₁ z₂ χ : CentralThree) :
    threeWalshBlockRadius u (a*binaryWalsh z₀ χ+b*binaryWalsh z₁ χ+c*binaryWalsh z₂ χ) =
    signedRadius u a b c (walshCoordinateDot (z₀+z₁) χ,walshCoordinateDot (z₀+z₂) χ) := by
  let w₀ := binaryWalsh z₀ χ
  let t := a*w₀+b*binaryWalsh z₁ χ+c*binaryWalsh z₂ χ
  have hSq : w₀^2 = 1 := binaryWalsh_sq z₀ χ
  have hForm : w₀*t =
      a + b*binaryWalsh (z₀+z₁) χ + c*binaryWalsh (z₀+z₂) χ := by
    simp only [binaryWalsh_add_frequency,← show w₀ = binaryWalsh z₀ χ from rfl]
    dsimp only [t]
    linear_combination a * hSq
  have hsign : w₀ = 1 ∨ w₀ = -1 := by
    dsimp only [w₀]
    rw [binaryWalsh_eq_dot,bitSign]
    split <;> simp
  unfold signedRadius
  have hp (z : CentralThree) : bitSign (walshCoordinateDot z χ) = binaryWalsh z χ :=
    (binaryWalsh_eq_dot z χ).symm
  simp only [hp]
  rw [← hForm]
  change threeWalshBlockRadius u t = threeWalshBlockRadius u (w₀*t)
  rcases hsign with h | h
  · simp [h]
  · have he : threeWalshBlockRadius u (-t) = threeWalshBlockRadius u t := by
      simp only [threeWalshBlockRadius,Complex.norm_def,Complex.normSq_apply,neg_mul_neg]
    simpa [h] using he.symm

/-- For three distinct central characters on three binary axes,
the shifted radius of each block is less than a fourth of the
sum of all eight radii. -/
theorem walshThreeRadius_mass (u a b c : ℝ) (z₀ z₁ z₂ : CentralThree)
    (h₀₁ : z₀ ≠ z₁) (h₀₂ : z₀ ≠ z₂) (h₁₂ : z₁ ≠ z₂) (hu : u ≠ 0)
    (χ : CentralThree) :
    let r (ψ : CentralThree) := threeWalshBlockRadius u
      (a*binaryWalsh z₀ ψ+b*binaryWalsh z₁ ψ+c*binaryWalsh z₂ ψ)
    4*r χ < ∑ ψ, r ψ := by
  let g (ψ : CentralThree) :=
    (walshCoordinateDot (z₀+z₁) ψ,walshCoordinateDot (z₀+z₂) ψ)
  have hNe (x y : CentralThree) (hne : x ≠ y) : x+y ≠ 0 := by
    intro hz
    apply hne
    funext i
    have he : x i + y i = 0 := congrFun hz i
    exact (show ∀ p q : ZMod 2, p+q=0 → p=q by decide) _ _ he
  have hDiff : z₀+z₁ ≠ z₀+z₂ := fun h => h₁₂ (add_left_cancel h)
  have fibre := fun s => walshTwoSigns_count (z₀+z₁) (z₀+z₂) (hNe _ _ h₀₁) (hNe _ _ h₀₂) hDiff s
  have hSum : (∑ ψ, signedRadius u a b c (g ψ)) = 2 * (threeWalshBlockRadii u a b c).sum := by
    rw [← Finset.sum_fiberwise' univ g (signedRadius u a b c)]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hCard (s : ZMod 2 × ZMod 2) : ((univ : Finset CentralThree).filter fun ψ => g ψ = s).card = 2 := fibre s
    simp_rw [hCard,Nat.cast_ofNat,← Finset.mul_sum,signedRadius_sum]
  dsimp only
  simp_rw [walshThreeRadius_relative u a b c z₀ z₁ z₂]
  exact hSum.symm ▸ threeWalshBlockRadii_total_gt_four u a b c _ hu (signedRadius_mem u a b c (g χ))

end PauliTomography

#print axioms PauliTomography.walshThreeRadius_mass
