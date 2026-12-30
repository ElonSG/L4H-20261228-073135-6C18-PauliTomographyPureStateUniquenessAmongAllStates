import PhysicalWalshBlocks

open Matrix

namespace PauliTomography

/-- Convert binary X and Z exponents to the frozen I, X, Y, Z order. -/
def binaryPauli (x z : ZMod 2) : Fin 4 :=
  if x = 0 then (if z = 0 then 0 else 3) else (if z = 0 then 1 else 2)

/-- The frozen two-qubit Pauli label for an active symplectic coordinate. -/
def activePauliLabel (x : ActiveFour) : PauliLabel 2 :=
  ![binaryPauli (x 0) (x 1), binaryPauli (x 2) (x 3)]

theorem activePauliLabel_bijective : Function.Bijective activePauliLabel := by decide

private def complexSign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private theorem complexSign_add (a b : ZMod 2) :
    complexSign (a + b) = complexSign a * complexSign b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [complexSign, show (1 : ZMod 2) + 1 = 0 by decide,
      show (1 : ZMod 2) ≠ 0 by decide]
  decide

private theorem local_swap (a b c d : ZMod 2) (i j : Fin 2) :
    (∑ k : Fin 2, singlePauli (binaryPauli a b) i k * singlePauli (binaryPauli c d) k j) =
      complexSign (a * d + b * c) *
        (∑ k : Fin 2, singlePauli (binaryPauli c d) i k * singlePauli (binaryPauli a b) k j) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    rcases h c with rfl | rfl <;> rcases h d with rfl | rfl <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, binaryPauli, singlePauli, complexSign, Complex.I_mul_I,
      show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  all_goals decide

private theorem observable_mul_entries {n : ℕ} (p q : PauliLabel n) (i j : QubitIndex n) :
    (pauliObservable p * pauliObservable q) i j =
      ∏ a : Fin n, ∑ k : Fin 2, singlePauli (p a) (i a) k * singlePauli (q a) k (j a) := by
  classical
  simp only [Matrix.mul_apply, pauliObservable, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (a : Fin n) (k : Fin 2) =>
    singlePauli (p a) (i a) k * singlePauli (q a) k (j a))).symm

private theorem active_pauli_swap (x y : ActiveFour) :
    pauliObservable (activePauliLabel x) * pauliObservable (activePauliLabel y) =
      complexSign (activePairing x y) •
        (pauliObservable (activePauliLabel y) * pauliObservable (activePauliLabel x)) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, observable_mul_entries, activePauliLabel,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [local_swap, local_swap (x 2), activePairing,
    show x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 =
      (x 0 * y 1 + x 1 * y 0) + (x 2 * y 3 + x 3 * y 2) by ring,
    complexSign_add (x 0 * y 1 + x 1 * y 0) (x 2 * y 3 + x 3 * y 2)]
  ring

theorem active_pauli_commute (x y : ActiveFour) (h : activePairing x y = 0) :
    pauliObservable (activePauliLabel x) * pauliObservable (activePauliLabel y) =
      pauliObservable (activePauliLabel y) * pauliObservable (activePauliLabel x) := by
  simpa [h, complexSign] using active_pauli_swap x y

/-- The frozen two-qubit Pauli factors are involutions. -/
theorem active_pauli_square (p : PauliLabel 2) : pauliObservable p * pauliObservable p = 1 := by
  have hs (q : Fin 4) (i j : Fin 2) :
      (∑ k : Fin 2, singlePauli q i k * singlePauli q k j) = if i = j then 1 else 0 := by
    fin_cases q <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, singlePauli, Complex.I_mul_I]
  ext i j
  rw [observable_mul_entries, Matrix.one_apply]
  simp_rw [hs]
  rw [Fintype.prod_ite_zero]
  simp only [← funext_iff, Finset.prod_const_one]

private def centralDot (z χ : CentralTwo) : ZMod 2 :=
  z 0 * χ 0 + z 1 * χ 1

private def conjugatingCoordinate (z : ActiveFour →ₗ[ZMod 2] CentralTwo)
    (χ : CentralTwo) : ActiveFour :=
  ![centralDot (z (activeUnit 1)) χ, centralDot (z (activeUnit 0)) χ,
    centralDot (z (activeUnit 3)) χ, centralDot (z (activeUnit 2)) χ]

private theorem dual_pairing (z : ActiveFour →ₗ[ZMod 2] CentralTwo)
    (χ : CentralTwo) (x : ActiveFour) :
    activePairing (conjugatingCoordinate z χ) x = centralDot (z x) χ := by
  have h := activeLineBasis.sum_repr x
  have hrepr (i : Fin 4) : activeLineBasis.repr x i = x i := by
    simp [activeLineBasis]
  simp_rw [hrepr, activeLineBasis_apply] at h
  conv_rhs => rw [← h, map_sum]
  simp only [conjugatingCoordinate, activePairing, Matrix.cons_val_zero, Matrix.cons_val_one,
    centralDot, Fin.sum_univ_four, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- A linear central-frequency selection gives a physical Pauli conjugation
on the active two-qubit register. -/
theorem exists_walsh_pauli_conjugation (z : ActiveFour →ₗ[ZMod 2] CentralTwo)
    (χ : CentralTwo) :
    ∃ U : RegisterMatrix 2, U.IsHermitian ∧ U * U = 1 ∧
      ∀ x, U * pauliObservable (activePauliLabel x) * U =
        (centralCharacter (z x) χ : ℂ) • pauliObservable (activePauliLabel x) := by
  let y := conjugatingCoordinate z χ
  let U := pauliObservable (activePauliLabel y)
  have hU : U * U = 1 := active_pauli_square _
  refine ⟨U, observable_isHermitian _, hU, ?_⟩
  intro x
  have hsign : complexSign (activePairing y x) = (centralCharacter (z x) χ : ℂ) := by
    rw [dual_pairing]
    unfold centralDot complexSign centralCharacter
    split <;> simp
  calc
    U * pauliObservable (activePauliLabel x) * U =
        (complexSign (activePairing y x) • (pauliObservable (activePauliLabel x) * U)) * U := by
          rw [show U * pauliObservable (activePauliLabel x) = _ from active_pauli_swap y x]
    _ = (centralCharacter (z x) χ : ℂ) • pauliObservable (activePauliLabel x) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc _ U U, hU, Matrix.mul_one, hsign]

end PauliTomography

#print axioms PauliTomography.activePauliLabel_bijective
#print axioms PauliTomography.exists_walsh_pauli_conjugation
