import PauliOmittedKernel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Matrix
open scoped ComplexOrder

namespace PauliTomography

/-- Each disjoint pair replaces two unit bounds by a single unit bound. -/
theorem sum_sq_le_card_sub_pairs {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (k : ℕ) (e : Fin k × Bool ↪ ι)
    (he : ∀ i, e i ∈ s) (hunit : ∀ i ∈ s, x i ^ 2 ≤ 1)
    (hpair : ∀ i, x (e (i, false)) ^ 2 + x (e (i, true)) ^ 2 ≤ 1) :
    ∑ i ∈ s, x i ^ 2 ≤ (s.card : ℝ) - k := by
  classical
  let V := Finset.univ.map e
  have hVs : V ⊆ s := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact he i
  have hVc : V.card = 2 * k := by simp [V, mul_comm]
  have hV : ∑ i ∈ V, x i ^ 2 ≤ (k : ℝ) := by
    rw [Finset.sum_map, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    calc
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by simpa only [add_comm] using hpair i
      _ = _ := by simp
  have hrest : ∑ i ∈ s \ V, x i ^ 2 ≤ ((s \ V).card : ℝ) :=
    (Finset.sum_le_sum fun i hi => hunit i (Finset.mem_sdiff.mp hi).1).trans_eq (by simp)
  have hcards : ((s \ V).card : ℝ) + (V.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hVs)
  have hVc' : (V.card : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hVc
  rw [← Finset.sum_sdiff hVs]
  linarith

variable {ι : Type*} [Fintype ι]

/-- Expected value in a vector, using the real part of its quadratic form. -/
noncomputable def vectorExpectation (v : ι → ℂ) (A : Matrix ι ι ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

private theorem vectorExpectation_add (v : ι → ℂ) (A B : Matrix ι ι ℂ) :
    vectorExpectation v (A + B) = vectorExpectation v A + vectorExpectation v B := by
  simp [vectorExpectation, add_mulVec, dotProduct_add]

private theorem vectorExpectation_smul (v : ι → ℂ) (a : ℝ) (A : Matrix ι ι ℂ) :
    vectorExpectation v ((a : ℂ) • A) = a * vectorExpectation v A := by
  unfold vectorExpectation
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp [Complex.mul_re]

theorem vectorExpectation_sum (v : ι → ℂ)
    {σ : Type*} (s : Finset σ) (a : σ → ℝ) (A : σ → Matrix ι ι ℂ) :
    vectorExpectation v (∑ i ∈ s, (a i : ℂ) • A i) =
      ∑ i ∈ s, a i * vectorExpectation v (A i) := by
  calc
    _ = ∑ i ∈ s, vectorExpectation v ((a i : ℂ) • A i) := by
      simp only [vectorExpectation, sum_mulVec, dotProduct_sum, Complex.re_sum]
    _ = _ := Finset.sum_congr rfl fun i _ => vectorExpectation_smul v (a i) (A i)

variable [DecidableEq ι]

/-- The squared expected value of a Hermitian matrix is bounded by its
second moment in a normalized vector. -/
theorem vectorExpectation_sq_le (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (vectorExpectation v A) ^ 2 ≤ vectorExpectation v (A * A) := by
  let a := vectorExpectation v A
  let B := A - (a : ℂ) • 1
  have hB : B.IsHermitian := hA.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hB₂ : (B * B).PosSemidef := by
    simpa only [hB.eq] using posSemidef_conjTranspose_mul_self B
  have hpos : 0 ≤ vectorExpectation v (B * B) :=
    (Complex.le_def.mp (hB₂.dotProduct_mulVec_nonneg v)).1
  have hmat : B * B = A * A + ((-2 * a : ℝ) : ℂ) • A + ((a ^ 2 : ℝ) : ℂ) • 1 := by
    dsimp [B]
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    module
  have hone : vectorExpectation v (1 : Matrix ι ι ℂ) = 1 := by
    simp [vectorExpectation, hv]
  rw [hmat, vectorExpectation_add, vectorExpectation_add,
    vectorExpectation_smul, vectorExpectation_smul, hone] at hpos
  change 0 ≤ vectorExpectation v (A * A) + (-2 * a) * a + a ^ 2 * 1 at hpos
  nlinarith

/-- A Hermitian involution has vector expectation of magnitude at most one. -/
theorem vectorExpectation_involution_sq_le (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hA₂ : A * A = 1) :
    vectorExpectation v A ^ 2 ≤ 1 := by
  have h := vectorExpectation_sq_le v hv A hA
  simpa [hA₂, vectorExpectation, hv] using h

/-- The two expectations of anticommuting Hermitian involutions have
squared sum at most one. -/
theorem vectorExpectation_anticommuting_sq_le (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1)
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA₂ : A * A = 1) (hB₂ : B * B = 1) (hab : A * B + B * A = 0) :
    vectorExpectation v A ^ 2 + vectorExpectation v B ^ 2 ≤ 1 := by
  let a := vectorExpectation v A
  let b := vectorExpectation v B
  let C := (a : ℂ) • A + (b : ℂ) • B
  have hC : C.IsHermitian :=
    (hA.smul (by simp [IsSelfAdjoint])).add (hB.smul (by simp [IsSelfAdjoint]))
  have hC₂ : C * C = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • 1 := by
    calc
      C * C = ((a ^ 2 : ℝ) : ℂ) • (A * A) + ((b ^ 2 : ℝ) : ℂ) • (B * B) +
          ((a * b : ℝ) : ℂ) • (A * B + B * A) := by
        dsimp [C]
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_add]
        module
      _ = _ := by rw [hA₂, hB₂, hab, smul_zero, add_zero, Complex.ofReal_add, add_smul]
  have hCexp : vectorExpectation v C = a ^ 2 + b ^ 2 := by
    rw [vectorExpectation_add, vectorExpectation_smul, vectorExpectation_smul]
    change a * a + b * b = a ^ 2 + b ^ 2
    ring
  have h := vectorExpectation_sq_le v hv C hC
  rw [hCexp, hC₂, vectorExpectation_smul] at h
  simp only [vectorExpectation, one_mulVec, hv, Complex.one_re, mul_one] at h
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- The frozen tensor Pauli observables are involutions. -/
theorem observable_square {n : ℕ} (p : PauliLabel n) :
    pauliObservable p * pauliObservable p = 1 := by
  classical
  have hletter (k : Fin 4) (i j : Fin 2) :
      (∑ a : Fin 2, singlePauli k i a * singlePauli k a j) = if i = j then 1 else 0 := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, singlePauli, Complex.I_mul_I]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [pauliObservable, Matrix.of_apply, ← Finset.prod_mul_distrib]
  have h := (Fintype.prod_sum (fun (a : Fin n) (k : Fin 2) =>
    singlePauli (p a) (i a) k * singlePauli (p a) k (j a))).symm
  rw [h]
  simp_rw [hletter]
  rw [Fintype.prod_ite_zero]
  simp only [← funext_iff, Finset.prod_const_one]

end PauliTomography

#print axioms PauliTomography.sum_sq_le_card_sub_pairs
#print axioms PauliTomography.vectorExpectation_anticommuting_sq_le
#print axioms PauliTomography.observable_square
