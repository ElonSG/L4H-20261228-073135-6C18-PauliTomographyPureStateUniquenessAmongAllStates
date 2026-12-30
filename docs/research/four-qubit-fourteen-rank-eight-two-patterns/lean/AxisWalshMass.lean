import ThreeTermWalshMass
import RankEightTripleRadius

open Finset

namespace PauliTomography

/-- A Walsh linear combination on each active axis. -/
def activeAxisSum {k : ℕ} (p : Fin k → ActiveAxis) (c : Fin k → ℝ) (z : Fin k → CentralThree)
    (χ : CentralThree) (a : ActiveAxis) : ℝ :=
  ∑ i, if p i = a then c i * binaryWalsh (z i) χ else 0

private theorem finite_walsh_average {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (c : ι → ℝ) (z : ι → CentralThree) (hz : Set.InjOn z (A : Set ι)) {i : ι} (hi : i ∈ A) :
    (∑ χ : CentralThree, binaryWalsh (z i) χ * (∑ j ∈ A, c j * binaryWalsh (z j) χ)) =
      8 * c i := by
  have hOrtho (u v : CentralThree) :
      (∑ χ, binaryWalsh u χ * binaryWalsh v χ) = if u = v then 8 else 0 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using binaryWalsh_orthogonal u v
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hInner (j : ι) :
      (∑ χ : CentralThree, binaryWalsh (z i) χ * (c j * binaryWalsh (z j) χ)) =
        c j * (if z i = z j then 8 else 0) := by
    rw [← hOrtho, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [hInner]
  rw [sum_eq_single_of_mem i hi]
  · simp
    ring
  · intro j hj hji
    have hn : z i ≠ z j := fun h => hji ((hz hi hj h).symm)
    simp [hn]

private theorem axis_sum_abs (k : ℕ) (p : Fin k → ActiveAxis) (c : Fin k → ℝ) (z : Fin k → CentralThree)
    (hInj : Function.Injective (fun i => (p i, z i))) (a : ActiveAxis)
    (hSmall : (univ.filter fun i => p i = a).card ≤ 3) (χ : CentralThree) :
    4 * |activeAxisSum p c z χ a| ≤ ∑ x, |activeAxisSum p c z x a| := by
  classical
  let A : Finset (Fin k) := univ.filter (fun i => p i = a)
  have hA : Set.InjOn z (A : Set (Fin k)) := by
    intro i hi j hj hz
    exact hInj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hz)
  simpa only [activeAxisSum, A, Finset.sum_filter] using
    walsh_support_le_three_abs_mass A c z hSmall hA χ

/-- For grouped active axes that carry at most three terms each, the
total radius is at least four times the largest radius. -/
theorem walsh_axis_radius_mass {k : ℕ} (p : Fin k → ActiveAxis) (c : Fin k → ℝ)
    (z : Fin k → CentralThree) (hInj : Function.Injective (fun i => (p i, z i)))
    (hSmall : ∀ a : ActiveAxis, (univ.filter fun i => p i = a).card ≤ 3)
    (hSome : ∃ i, c i ≠ 0) :
    let r χ := Real.sqrt (∑ a : ActiveAxis, (activeAxisSum p c z χ a)^2)
    ∃ R : ℝ, 0 < R ∧ (∀ χ, r χ ≤ R) ∧ 4 * R ≤ ∑ χ, r χ := by
  classical
  let r χ := Real.sqrt (∑ a : ActiveAxis, (activeAxisSum p c z χ a)^2)
  let f (χ : CentralThree) : EuclideanSpace ℝ ActiveAxis :=
    WithLp.toLp 2 (fun a => |activeAxisSum p c z χ a|)
  have hNorm (χ : CentralThree) : ‖f χ‖ = r χ := by
    rw [EuclideanSpace.norm_eq]
    simp [f, r, sq_abs]
  obtain ⟨χ, _, hMax⟩ := Finset.exists_max_image (univ : Finset CentralThree) r univ_nonempty
  have hUpper (x : CentralThree) : r x ≤ r χ := hMax x (mem_univ x)
  have hPositive : 0 < r χ := by
    obtain ⟨i, hi⟩ := hSome
    by_contra! hz
    have hF (x : CentralThree) : f x = 0 := by
      apply norm_eq_zero.mp
      rw [hNorm]
      exact le_antisymm ((hUpper x).trans hz) (Real.sqrt_nonneg _)
    let A : Finset (Fin k) := univ.filter fun j => p j = p i
    have hAi : i ∈ A := by simp [A]
    have hA : Set.InjOn z (A : Set (Fin k)) := by
      intro j hj l hl he
      exact hInj (Prod.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm) he)
    have hAvg := finite_walsh_average A c z hA hAi
    have hZero (x : CentralThree) : ∑ j ∈ A, c j * binaryWalsh (z j) x = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ ActiveAxis => v (p i)) (hF x)
      change |activeAxisSum p c z x (p i)| = 0 at h
      simpa only [activeAxisSum, A, Finset.sum_filter] using abs_eq_zero.mp h
    simp only [hZero, mul_zero, sum_const_zero] at hAvg
    exact hi (by linarith)
  refine ⟨r χ, hPositive, hUpper, ?_⟩
  let G : EuclideanSpace ℝ ActiveAxis := ∑ x : CentralThree, f x
  have hCoord (a : ActiveAxis) : G a = ∑ x, |activeAxisSum p c z x a| := by
    exact map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ActiveAxis => ℝ) a) f univ
  have hLower : 4*r χ ≤ ‖G‖ := by
    rw [← hNorm, ← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4), ← norm_smul]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro a _
    change (abs (4 * |activeAxisSum p c z χ a|)) ^ 2 ≤ |G a| ^ 2
    rw [hCoord]
    have hLeft : 0 ≤ 4 * |activeAxisSum p c z χ a| := mul_nonneg (by norm_num) (abs_nonneg _)
    have hRight : 0 ≤ ∑ x, |activeAxisSum p c z x a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    rw [abs_of_nonneg hLeft, abs_of_nonneg hRight]
    exact (sq_le_sq₀ hLeft hRight).mpr (axis_sum_abs k p c z hInj a (hSmall a) χ)
  have hUpperNorm : ‖G‖ ≤ ∑ x, r x := by
    simpa only [G, hNorm] using norm_sum_le (s := (univ : Finset CentralThree)) f
  exact hLower.trans hUpperNorm

end PauliTomography

#print axioms PauliTomography.walsh_axis_radius_mass
