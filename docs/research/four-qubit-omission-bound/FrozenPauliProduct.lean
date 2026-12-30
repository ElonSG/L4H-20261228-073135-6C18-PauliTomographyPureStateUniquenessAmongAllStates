import PauliMeasurementTransport
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

open Matrix Finset

namespace PauliTomography

/-- Binary Pauli addition in the frozen I, X, Y, Z ordering. -/
def pauliLetterAdd (p q : Fin 4) : Fin 4 :=
  if p = 0 then q else if q = 0 then p else if p = q then 0 else
    if p = 1 ∨ q = 1 then (if p = 2 ∨ q = 2 then 3 else 2) else 1

/-- Local commutation character in the frozen I, X, Y, Z ordering. -/
def pauliLetterSign (p q : Fin 4) : ℂ :=
  if p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q then -1 else 1

/-- The four possible phases in the product of two frozen Pauli letters. -/
noncomputable def pauliLetterPhase (p q : Fin 4) : ℂ :=
  if p = 0 ∨ q = 0 ∨ p = q then 1
  else if (p,q) ∈ ({(1,2),(2,3),(3,1)} : Finset (Fin 4 × Fin 4)) then Complex.I
  else -Complex.I

private theorem letter_phase_ne_zero (p q : Fin 4) : pauliLetterPhase p q ≠ 0 := by
  unfold pauliLetterPhase
  split
  · norm_num
  · split <;> simp

private theorem letter_product (p q : Fin 4) (i j : Fin 2) :
    (∑ k : Fin 2, singlePauli p i k * singlePauli q k j) =
      pauliLetterPhase p q * singlePauli (pauliLetterAdd p q) i j := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, singlePauli, pauliLetterPhase, pauliLetterAdd,
      Complex.I_mul_I]

private theorem letter_symm (p q : Fin 4) : pauliLetterAdd p q = pauliLetterAdd q p := by
  have h : ∀ p q : Fin 4, pauliLetterAdd p q = pauliLetterAdd q p := by decide
  exact h p q

private theorem letter_phase_swap (p q : Fin 4) :
    pauliLetterPhase p q = pauliLetterSign p q * pauliLetterPhase q p := by
  fin_cases p <;> fin_cases q <;>
    norm_num [pauliLetterPhase, pauliLetterSign]

/-- The underlying label of a frozen tensor Pauli product. -/
def pauliLabelAdd {n : ℕ} (p q : PauliLabel n) : PauliLabel n :=
  fun i => pauliLetterAdd (p i) (q i)

/-- The nonzero scalar phase of a frozen tensor Pauli product. -/
noncomputable def pauliProductPhase {n : ℕ} (p q : PauliLabel n) : ℂ :=
  ∏ i, pauliLetterPhase (p i) (q i)

/-- The sign for reversing two frozen Pauli factors. -/
noncomputable def pauliProductSign {n : ℕ} (p q : PauliLabel n) : ℂ :=
  ∏ i, pauliLetterSign (p i) (q i)

theorem pauliProductPhase_ne_zero {n : ℕ} (p q : PauliLabel n) :
    pauliProductPhase p q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => letter_phase_ne_zero (p i) (q i))

theorem observable_product {n : ℕ} (p q : PauliLabel n) :
    pauliObservable p * pauliObservable q =
      pauliProductPhase p q • pauliObservable (pauliLabelAdd p q) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, pauliObservable, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Matrix.smul_apply, smul_eq_mul]
  have h := (Fintype.prod_sum (fun (a : Fin n) (k : Fin 2) =>
    singlePauli (p a) (i a) k * singlePauli (q a) k (j a))).symm
  rw [h]
  simp_rw [letter_product]
  rw [Finset.prod_mul_distrib]
  rfl

theorem observable_swap {n : ℕ} (p q : PauliLabel n) :
    pauliObservable p * pauliObservable q =
      pauliProductSign p q • (pauliObservable q * pauliObservable p) := by
  rw [observable_product p q, observable_product q p, smul_smul]
  have hl : pauliLabelAdd p q = pauliLabelAdd q p := funext (fun i => letter_symm _ _)
  rw [hl]
  congr 1
  unfold pauliProductPhase pauliProductSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact letter_phase_swap _ _

theorem pauliObservable_identity {n : ℕ} :
    pauliObservable (fun _ : Fin n => (0 : Fin 4)) = 1 := by
  classical
  ext i j
  simp only [pauliObservable, Matrix.of_apply, singlePauli, ite_true, Matrix.one_apply]
  rw [Fintype.prod_ite_zero]
  simp only [← funext_iff, Finset.prod_const_one]

theorem frozen_observable_square {n : ℕ} (p : PauliLabel n) :
    pauliObservable p * pauliObservable p = 1 := by
  rw [observable_product]
  have h : ∀ a : Fin 4, pauliLetterAdd a a = 0 := by decide
  have hlabel : pauliLabelAdd p p = fun _ => 0 := funext (fun _ => h _)
  rw [hlabel, pauliObservable_identity]
  simp [pauliProductPhase, pauliLetterPhase]

end PauliTomography

#print axioms PauliTomography.observable_product
#print axioms PauliTomography.observable_swap
#print axioms PauliTomography.frozen_observable_square
