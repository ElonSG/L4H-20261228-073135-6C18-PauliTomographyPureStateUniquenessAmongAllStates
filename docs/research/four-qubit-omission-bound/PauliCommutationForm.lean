import FourQubitAlternatingSupport

open Matrix

namespace PauliTomography

private def localPairing (p q : Fin 4) : ZMod 2 :=
  if p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q then 1 else 0

private def pairingSign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

private theorem pairingSign_add (a b : ZMod 2) :
    pairingSign (a + b) = pairingSign a * pairingSign b := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [pairingSign, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]

private theorem pairingSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    pairingSign (∑ i ∈ s, f i) = ∏ i ∈ s, pairingSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairingSign]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat, pairingSign_add, ih]

private theorem single_swap (p q : Fin 4) (i j : Fin 2) :
    (∑ k : Fin 2, singlePauli p i k * singlePauli q k j) =
      pairingSign (localPairing p q) *
        (∑ k : Fin 2, singlePauli q i k * singlePauli p k j) := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, singlePauli, localPairing, pairingSign,
      Complex.I_mul_I, show (1 : ZMod 2) ≠ 0 by decide]

/-- The binary Pauli commutation pairing of two frozen labels. -/
def commutationPairing {n : ℕ} (p q : PauliLabel n) : ZMod 2 :=
  ∑ a : Fin n, localPairing (p a) (q a)

theorem commutationPairing_diag {n : ℕ} (p : PauliLabel n) :
    commutationPairing p p = 0 := by
  simp [commutationPairing, localPairing]

theorem commutationPairing_symm {n : ℕ} (p q : PauliLabel n) :
    commutationPairing p q = commutationPairing q p := by
  unfold commutationPairing
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [localPairing]
  simp only [show (p i ≠ 0 ∧ q i ≠ 0 ∧ p i ≠ q i) ↔ (q i ≠ 0 ∧ p i ≠ 0 ∧ q i ≠ p i) by
    constructor <;> rintro ⟨ha, hb, hc⟩ <;> exact ⟨hb, ha, Ne.symm hc⟩]

private theorem observable_mul_apply {n : ℕ} (p q : PauliLabel n) (i j : QubitIndex n) :
    (pauliObservable p * pauliObservable q) i j =
      ∏ a : Fin n, ∑ k : Fin 2, singlePauli (p a) (i a) k * singlePauli (q a) k (j a) := by
  classical
  simp only [Matrix.mul_apply, pauliObservable, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (a : Fin n) (k : Fin 2) =>
    singlePauli (p a) (i a) k * singlePauli (q a) k (j a))).symm

/-- A nonzero binary pairing supplies the anticommuting matrix equation. -/
theorem observables_anticommute_of_nonzero_pairing {n : ℕ} (p q : PauliLabel n)
    (hne : commutationPairing p q ≠ 0) :
    pauliObservable p * pauliObservable q + pauliObservable q * pauliObservable p = 0 := by
  classical
  have hsign : pairingSign (commutationPairing p q) = -1 := ite_eq_right hne
  have hmul : pauliObservable p * pauliObservable q = -(pauliObservable q * pauliObservable p) := by
    ext i j
    simp only [Matrix.neg_apply, observable_mul_apply]
    simp_rw [single_swap (p _) (q _)]
    rw [Finset.prod_mul_distrib, ← pairingSign_sum, ← commutationPairing, hsign, neg_one_mul]
  rw [hmul, neg_add_cancel]

/-- An invertible six-label commutation matrix forces at least twelve
omissions in any four-qubit UDP/UDA separation. -/
theorem four_qubit_support_ge_twelve_of_commutation_det_ne_zero
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hbad : ¬pauliUDA S)
    (p : Fin 6 ↪ PauliLabel 4) (hp : ∀ i, p i ∉ S)
    (hdet : (Matrix.of fun i j => commutationPairing (p i) (p j)).det ≠ 0) :
    12 ≤ (omittedLabels S).card :=
  four_qubit_support_ge_twelve_of_alternating_submatrix hUDP hbad p hp
    (Matrix.of fun i j => commutationPairing (p i) (p j))
    (fun i j => commutationPairing_symm (p i) (p j))
    (fun i => commutationPairing_diag (p i)) hdet
    (fun i j h => observables_anticommute_of_nonzero_pairing (p i) (p j) h)

end PauliTomography

#print axioms PauliTomography.observables_anticommute_of_nonzero_pairing
#print axioms PauliTomography.four_qubit_support_ge_twelve_of_commutation_det_ne_zero
