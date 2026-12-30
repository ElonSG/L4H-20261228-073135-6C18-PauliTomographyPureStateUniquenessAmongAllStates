import PauliTransvectionUnitary

open Matrix Finset Unitary

namespace PauliTomography

abbrev BinaryPauli (n : ℕ) := Fin n → ZMod 2 × ZMod 2

def letterBinary : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun p := (if p = 0 ∨ p = 3 then 0 else 1, if p = 0 ∨ p = 1 then 0 else 1)
  invFun x := if x.1 = 0 then (if x.2 = 0 then 0 else 3) else (if x.2 = 0 then 1 else 2)
  left_inv := by decide
  right_inv := by decide

/-- The explicit binary coordinate identification of frozen Pauli labels. -/
def frozenBinaryEquiv (n : ℕ) : PauliLabel n ≃ BinaryPauli n :=
  Equiv.piCongrRight (fun _ => letterBinary)

def frozenBinaryPairing {n : ℕ} (p q : BinaryPauli n) : ZMod 2 :=
  ∑ i, ((p i).1 * (q i).2 + (p i).2 * (q i).1)

private theorem frozenBinaryEquiv_apply {n : ℕ} (p : PauliLabel n) (i : Fin n) :
    frozenBinaryEquiv n p i = letterBinary (p i) := rfl

theorem frozenBinaryEquiv_add {n : ℕ} (p q : PauliLabel n) :
    frozenBinaryEquiv n (pauliLabelAdd p q) = frozenBinaryEquiv n p + frozenBinaryEquiv n q := by
  have h : ∀ p q : Fin 4, letterBinary (pauliLetterAdd p q) = letterBinary p + letterBinary q := by decide
  funext i
  exact h _ _

private def binarySign (p : ZMod 2) : ℂ := if p = 0 then 1 else -1

private theorem binarySign_add (p q : ZMod 2) : binarySign (p + q) = binarySign p * binarySign q := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h p with rfl | rfl <;> rcases h q with rfl | rfl <;>
    simp [binarySign, show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem binarySign_sum {ι : Type*} (t : Finset ι) (p : ι → ZMod 2) :
    binarySign (∑ i ∈ t, p i) = ∏ i ∈ t, binarySign (p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [binarySign]
  | insert i t hi ht => rw [sum_insert hi, prod_insert hi, binarySign_add, ht]

private theorem letterBinary_sign (p q : Fin 4) :
    pauliLetterSign p q =
      binarySign ((letterBinary p).1 * (letterBinary q).2 + (letterBinary p).2 * (letterBinary q).1) := by
  have h : ∀ p q : Fin 4,
      (p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q) ↔
        (letterBinary p).1 * (letterBinary q).2 + (letterBinary p).2 * (letterBinary q).1 ≠ 0 := by decide
  have hq := h p q
  unfold pauliLetterSign binarySign
  split <;> simp_all

theorem frozenBinaryPairing_sign {n : ℕ} (p q : PauliLabel n) :
    pauliProductSign p q =
      if frozenBinaryPairing (frozenBinaryEquiv n p) (frozenBinaryEquiv n q) = 0 then 1 else -1 := by
  unfold pauliProductSign
  simp_rw [letterBinary_sign, ← frozenBinaryEquiv_apply]
  rw [← binarySign_sum]
  rfl

theorem frozenBinaryPairing_add_right {n : ℕ} (a b c : BinaryPauli n) :
    frozenBinaryPairing a (b + c) = frozenBinaryPairing a b + frozenBinaryPairing a c := by
  unfold frozenBinaryPairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (a i).1 * ((b i).2 + (c i).2) + (a i).2 * ((b i).1 + (c i).1) = _
  ring

theorem frozenBinaryPairing_smul_right {n : ℕ} (s : ZMod 2) (a b : BinaryPauli n) :
    frozenBinaryPairing a (s • b) = s * frozenBinaryPairing a b := by
  unfold frozenBinaryPairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a i).1 * (s * (b i).2) + (a i).2 * (s * (b i).1) = _
  ring

theorem frozenBinaryPairing_diag {n : ℕ} (a : BinaryPauli n) : frozenBinaryPairing a a = 0 := by
  have h : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
  unfold frozenBinaryPairing
  simp [h]

def binaryTransvection {n : ℕ} (d q : BinaryPauli n) : BinaryPauli n :=
  q + frozenBinaryPairing d q • d

theorem binaryTransvection_involutive {n : ℕ} (d : BinaryPauli n) :
    Function.Involutive (binaryTransvection d) := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  intro x
  unfold binaryTransvection
  simp only [frozenBinaryPairing_add_right, frozenBinaryPairing_smul_right, frozenBinaryPairing_diag,
    mul_zero, add_zero, add_assoc, ← add_smul, h, zero_smul]

def binaryTransvectionEquiv {n : ℕ} (d : BinaryPauli n) : BinaryPauli n ≃ BinaryPauli n where
  toFun := binaryTransvection d
  invFun := binaryTransvection d
  left_inv := binaryTransvection_involutive d
  right_inv := binaryTransvection_involutive d

def frozenTransvectionEquiv {n : ℕ} (d : PauliLabel n) : PauliLabel n ≃ PauliLabel n :=
  (frozenBinaryEquiv n).trans ((binaryTransvectionEquiv (frozenBinaryEquiv n d)).trans (frozenBinaryEquiv n).symm)

/-- A Pauli quarter-turn acts on every frozen label by its binary
symplectic transvection, with some nonzero multiplier. -/
theorem frozenTransvection_realized {n : ℕ} (d : PauliLabel n) :
    ∃ s : PauliLabel n → ℂ, (∀ q, s q ≠ 0) ∧
      ∀ q, conjStarAlgAut ℂ (RegisterMatrix n) (pauliQuarterTurn d) (pauliObservable q) =
        s q • pauliObservable (frozenTransvectionEquiv d q) := by
  classical
  have ha : ∀ q : PauliLabel n,
      (if pauliProductSign d q = 1 then q else pauliLabelAdd d q) = frozenTransvectionEquiv d q := by
    intro q
    apply (frozenBinaryEquiv n).injective
    change frozenBinaryEquiv n (if pauliProductSign d q = 1 then q else pauliLabelAdd d q) =
      frozenBinaryEquiv n ((frozenBinaryEquiv n).symm (binaryTransvection (frozenBinaryEquiv n d) (frozenBinaryEquiv n q)))
    rw [Equiv.apply_symm_apply, frozenBinaryPairing_sign]
    unfold binaryTransvection
    by_cases h : frozenBinaryPairing (frozenBinaryEquiv n d) (frozenBinaryEquiv n q) = 0
    · simp [h]
    · have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      simp [hz _ h, show (-1 : ℂ) ≠ 1 by norm_num, frozenBinaryEquiv_add, add_comm]
  have h (q : PauliLabel n) :
      ∃ s : ℂ, s ≠ 0 ∧ conjStarAlgAut ℂ (RegisterMatrix n) (pauliQuarterTurn d) (pauliObservable q) =
        s • pauliObservable (frozenTransvectionEquiv d q) := by
    simpa only [ha q] using pauliQuarterTurn_action d q
  choose s hs hact using h
  exact ⟨s,hs,hact⟩

end PauliTomography

#print axioms PauliTomography.frozenTransvection_realized
