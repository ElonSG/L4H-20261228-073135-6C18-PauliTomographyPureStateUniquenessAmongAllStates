import AlignedPauliSum
import SpectralSquareRigidity
import HilbertSumRigidity

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

abbrev NonidentityActive := {x : ActiveFour // x ≠ 0}

/-- A real active Pauli coefficient in the frozen basis. -/
noncomputable def activeCoefficient (H : RegisterMatrix 2) (x : ActiveFour) : ℝ :=
  (observableCoordinate H (activePauliLabel x)).re

/-- Split a finite central sum into its zero block and other blocks. -/
theorem central_sum_split {M : Type*} [AddCommMonoid M] (f : CentralTwo → M) :
    (∑ χ, f χ) = f 0 + ∑ χ : NonzeroCentral, f χ := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : CentralTwo)), add_comm]
  congr 1

/-- The nonidentity real Pauli coefficients on two qubits, with Euclidean norm. -/
noncomputable def tracelessPauliCoordinates (H : RegisterMatrix 2) :
    EuclideanSpace ℝ NonidentityActive :=
  WithLp.toLp 2 (fun x => (observableCoordinate H (activePauliLabel x)).re)

theorem identity_coordinate (H : RegisterMatrix 2) :
    (observableCoordinate H (activePauliLabel 0)).re = H.trace.re / 4 := by
  have hlabel : activePauliLabel 0 = (fun _ => 0) := by decide
  have hId : pauliObservable (activePauliLabel 0) = 1 := by
    rw [hlabel]
    ext i j
    simp only [pauliObservable, Matrix.of_apply, singlePauli, ite_true, Matrix.one_apply]
    rw [Fintype.prod_ite_zero]
    simp only [← funext_iff, Finset.prod_const_one]
  unfold observableCoordinate
  rw [hId, Matrix.one_mul, show (2 : ℂ) ^ 2 = (↑(4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]

theorem active_sum_split {M : Type*} [AddCommMonoid M] (f : ActiveFour → M) :
    (∑ x, f x) = f 0 + ∑ x : NonidentityActive, f x := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ActiveFour)), add_comm]
  congr 1

/-- Parseval's identity in the frozen two-qubit Pauli coordinates. -/
theorem traceless_norm_sq (H : RegisterMatrix 2) (hH : H.IsHermitian) :
    ‖tracelessPauliCoordinates H‖ ^ 2 =
      (H * H).trace.re / 4 - (H.trace.re / 4) ^ 2 := by
  classical
  let f (p : PauliLabel 2) := (observableCoordinate H p).re
  have hh : H = ∑ p, (f p : ℂ) • pauliObservable p := by
    simpa only [f, observableCoordinate_ofReal hH] using
      eq_sum_observableCoordinate (pauliTraceOrthogonal 2) H
  have horth : ∀ p q : PauliLabel 2,
      (pauliObservable p * pauliObservable q).trace = if p = q then (2 : ℂ)^2 else 0 :=
    pauliTraceOrthogonal 2
  have hsq : (H * H).trace.re = 4 * ∑ p, f p ^ 2 := by
    conv_lhs => rw [hh]
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, horth, Finset.mul_sum, pow_two,
      mul_assoc, mul_comm]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  let e : ActiveFour ≃ PauliLabel 2 := Equiv.ofBijective activePauliLabel activePauliLabel_bijective
  rw [← Equiv.sum_comp e] at hsq
  change (H * H).trace.re = 4 * ∑ x : ActiveFour, f (activePauliLabel x) ^ 2 at hsq
  rw [active_sum_split] at hsq
  have hzero : f (activePauliLabel 0) = H.trace.re / 4 := identity_coordinate H
  rw [hzero] at hsq
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ x : NonidentityActive, f (activePauliLabel x) ^ 2) = _
  linarith

/-- Coordinatewise signs preserve Euclidean norms of nonidentity coefficients. -/
theorem norm_sign_coordinates (v : EuclideanSpace ℝ NonidentityActive)
    (s : NonidentityActive → ℝ) (hs : ∀ x, s x ^ 2 = 1) :
    ‖WithLp.toLp 2 (fun x => s x * v x)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  change (s x * v x) ^ 2 = v x ^ 2
  rw [mul_pow, hs x, one_mul]

theorem pauli_coefficient_neg (H : RegisterMatrix 2) (x : ActiveFour) :
    (observableCoordinate (-H) (activePauliLabel x)).re =
      -(observableCoordinate H (activePauliLabel x)).re := by
  unfold observableCoordinate
  rw [Matrix.mul_neg, Matrix.trace_neg, neg_div, Complex.neg_re]

theorem pauli_coefficient_real_smul (a : ℝ) (H : RegisterMatrix 2) (x : ActiveFour) :
    (observableCoordinate ((a : ℂ) • H) (activePauliLabel x)).re =
      a * (observableCoordinate H (activePauliLabel x)).re := by
  unfold observableCoordinate
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  simp [Complex.mul_re]

end PauliTomography

#print axioms PauliTomography.traceless_norm_sq
#print axioms PauliTomography.norm_sign_coordinates
