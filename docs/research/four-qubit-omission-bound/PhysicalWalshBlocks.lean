import CentralWalsh
import PauliOmittedKernel

open Matrix

namespace PauliTomography

/-- The frozen Pauli label whose last two factors are central I or Z. -/
def activeCentralLabel (p : PauliLabel 2) (z : CentralTwo) : PauliLabel 4 :=
  Fin.append p (fun a => if z a = 0 then 0 else 3)

/-- The index of an active basis vector in a fixed central block. -/
def blockIndex (χ : CentralTwo) (i : QubitIndex 2) : QubitIndex 4 :=
  Fin.append i (fun a => (ZMod.finEquiv 2).symm (χ a))

/-- The physical diagonal block, retaining the frozen register coordinates. -/
noncomputable def physicalBlock (χ : CentralTwo) (H : RegisterMatrix 4) : RegisterMatrix 2 :=
  H.submatrix (blockIndex χ) (blockIndex χ)

private theorem single_central_diagonal (a b : ZMod 2) :
    singlePauli (if a = 0 then 0 else 3) ((ZMod.finEquiv 2).symm b) ((ZMod.finEquiv 2).symm b) =
      if a * b = 0 then 1 else -1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : (ZMod.finEquiv 2).symm 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).symm 1 = 1 := rfl
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [singlePauli, h0, h1, show (1 : ZMod 2) ≠ 0 by decide]

private theorem central_diagonal_product (z χ : CentralTwo) :
    (∏ a, singlePauli (if z a = 0 then 0 else 3)
      ((ZMod.finEquiv 2).symm (χ a)) ((ZMod.finEquiv 2).symm (χ a))) =
      (centralCharacter z χ : ℂ) := by
  simp only [Fin.prod_univ_two, single_central_diagonal, centralCharacter]
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (z 0 * χ 0) with h0 | h0 <;> rcases h (z 1 * χ 1) with h1 | h1 <;>
    norm_num [h0, h1, show (1 : ZMod 2) ≠ 0 by decide,
      show (1 : ZMod 2) + 1 = 0 by decide]

/-- In a central block the frozen tensor observable is its active Pauli
factor multiplied by the Walsh character of the central frequency. -/
theorem physicalBlock_observable (p : PauliLabel 2) (z χ : CentralTwo) :
    physicalBlock χ (pauliObservable (activeCentralLabel p z)) =
      (centralCharacter z χ : ℂ) • pauliObservable p := by
  ext i j
  change (∏ a : Fin (2 + 2), singlePauli (activeCentralLabel p z a)
    (blockIndex χ i a) (blockIndex χ j a)) = _
  rw [Fin.prod_univ_add]
  simp only [activeCentralLabel, blockIndex, Fin.append_left, Fin.append_right,
    central_diagonal_product, Matrix.smul_apply, smul_eq_mul, pauliObservable, Matrix.of_apply]
  exact mul_comm _ _

private theorem single_central_off_diagonal (a : ZMod 2) (b c : Fin 2) (h : b ≠ c) :
    singlePauli (if a = 0 then 0 else 3) b c = 0 := by
  split <;> simp [singlePauli, h]

/-- Different central indices give zero cross-block entries. -/
theorem observable_cross_block_eq_zero (p : PauliLabel 2) (z : CentralTwo)
    {χ ψ : CentralTwo} (h : χ ≠ ψ) (i j : QubitIndex 2) :
    pauliObservable (activeCentralLabel p z) (blockIndex χ i) (blockIndex ψ j) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ ψ a := by
    by_contra! hpoint
    exact h (funext hpoint)
  change (∏ a : Fin (2 + 2), singlePauli (activeCentralLabel p z a)
    (blockIndex χ i a) (blockIndex ψ j a)) = 0
  rw [Fin.prod_univ_add]
  simp only [activeCentralLabel, blockIndex, Fin.append_left, Fin.append_right]
  refine mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ a) ?_))
  exact single_central_off_diagonal (z a) _ _ (fun hab => ha ((ZMod.finEquiv 2).symm.injective hab))

/-- Assemble a matrix in the central I/Z normal form from real Pauli coefficients. -/
noncomputable def activeCentralExpansion (b : PauliLabel 2 → CentralTwo → ℝ) :
    RegisterMatrix 4 :=
  ∑ p, ∑ z, (b p z : ℂ) • pauliObservable (activeCentralLabel p z)

/-- Every computational basis index is uniquely an active index paired with
a physical central block. -/
def blockIndexEquiv : QubitIndex 2 × CentralTwo ≃ QubitIndex 4 where
  toFun x := blockIndex x.2 x.1
  invFun i := (fun a => i (Fin.castAdd 2 a),
    fun a => ZMod.finEquiv 2 (i (Fin.natAdd 2 a)))
  left_inv x := by
    rcases x with ⟨i,χ⟩
    apply Prod.ext
    · funext a
      exact Fin.append_left _ _ _
    · funext a
      change ZMod.finEquiv 2
        (Fin.append i (fun a => (ZMod.finEquiv 2).symm (χ a)) (Fin.natAdd 2 a)) = χ a
      rw [Fin.append_right, RingEquiv.apply_symm_apply]
  right_inv i := by
    funext a
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ a
    · intro b
      exact Fin.append_left _ _ _
    · intro b
      change Fin.append (fun c => i (Fin.castAdd 2 c))
        (fun c => (ZMod.finEquiv 2).symm (ZMod.finEquiv 2 (i (Fin.natAdd 2 c))))
        (Fin.natAdd 2 b) = i (Fin.natAdd 2 b)
      rw [Fin.append_right, RingEquiv.symm_apply_apply]

/-- The active Pauli coordinate of a physical block is its central Walsh sum. -/
theorem physicalBlock_coordinate (b : PauliLabel 2 → CentralTwo → ℝ)
    (p : PauliLabel 2) (χ : CentralTwo) :
    (observableCoordinate (physicalBlock χ (activeCentralExpansion b)) p).re =
      ∑ z, b p z * centralCharacter z χ := by
  classical
  have hb : physicalBlock χ (activeCentralExpansion b) =
      ∑ q, ∑ z, (b q z : ℂ) • ((centralCharacter z χ : ℂ) • pauliObservable q) := by
    ext i j
    simp only [physicalBlock, activeCentralExpansion, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun A : RegisterMatrix 2 => (b q z : ℂ) • A i j)
      (physicalBlock_observable q z χ)
  rw [hb]
  unfold observableCoordinate
  simp only [Finset.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have horth := pauliTraceOrthogonal 2
  unfold PauliTraceOrthogonal at horth
  simp_rw [horth]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_div]
    have hterm (z : CentralTwo) :
        ((b p z : ℂ) * ((centralCharacter z χ : ℂ) *
          (if p = p then (2 : ℂ) ^ 2 else 0))) / (2 : ℂ) ^ 2 =
          ((b p z * centralCharacter z χ : ℝ) : ℂ) := by
      simp only [ite_true, ← mul_assoc, Complex.ofReal_mul]
      exact mul_div_cancel_right₀ _ (by norm_num)
    have hsum : (∑ z, ((b p z : ℂ) * ((centralCharacter z χ : ℂ) *
        (if p = p then (2 : ℂ) ^ 2 else 0))) / (2 : ℂ) ^ 2) =
        ∑ z, ((b p z * centralCharacter z χ : ℝ) : ℂ) :=
      Finset.sum_congr rfl (fun z _ => hterm z)
    rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re]
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

/-- Walsh inversion recovers a frequency from the observable coordinates of
the four frozen physical blocks. -/
theorem physicalBlock_walsh_recover (b : PauliLabel 2 → CentralTwo → ℝ)
    (p : PauliLabel 2) (z : CentralTwo) :
    (∑ χ, centralCharacter z χ *
        (observableCoordinate (physicalBlock χ (activeCentralExpansion b)) p).re) =
      4 * b p z := by
  simp_rw [physicalBlock_coordinate]
  exact central_walsh_recover (b p) z

/-- Each absent Pauli coefficient gives a vanishing Walsh sum of the
actual diagonal-block Pauli coordinates. -/
theorem physicalBlock_walsh_missing (b : PauliLabel 2 → CentralTwo → ℝ)
    (p : PauliLabel 2) (z : CentralTwo) (hb : b p z = 0) :
    (∑ χ, centralCharacter z χ *
        (observableCoordinate (physicalBlock χ (activeCentralExpansion b)) p).re) = 0 := by
  rw [physicalBlock_walsh_recover, hb, mul_zero]

/-- A central I/Z observable pairs with a physical block diagonal by
summing its signed active trace pairings over the central indices. -/
theorem blockDiagonal_trace_pairing (B : CentralTwo → RegisterMatrix 2)
    (q : PauliLabel 4) :
    (pauliObservable q *
      (Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).trace =
      ∑ χ, (physicalBlock χ (pauliObservable q) * B χ).trace := by
  classical
  have htrace (A : RegisterMatrix 4) :
      (A.submatrix blockIndexEquiv blockIndexEquiv).trace = A.trace := by
    unfold Matrix.trace
    exact Equiv.sum_comp blockIndexEquiv (fun i => A i i)
  rw [← htrace _]
  rw [Matrix.submatrix_mul _ _ _ _ _ blockIndexEquiv.bijective]
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single χ]
  · rw [Matrix.blockDiagonal_apply_eq]
    rfl
  · intro ψ _ hψ
    rw [Matrix.blockDiagonal_apply_ne _ j i hψ, mul_zero]
  · simp

/-- For an I/Z frequency, the pairing with the block diagonal is the
corresponding Walsh sum of the active trace pairings. -/
theorem blockDiagonal_observable_pairing (B : CentralTwo → RegisterMatrix 2)
    (p : PauliLabel 2) (z : CentralTwo) :
    (pauliObservable (activeCentralLabel p z) *
      (Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).trace =
      ∑ χ, (centralCharacter z χ : ℂ) * (pauliObservable p * B χ).trace := by
  rw [blockDiagonal_trace_pairing]
  simp only [physicalBlock_observable]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- A central X or Y factor has zero trace pairing with any physical block
diagonal matrix. -/
theorem blockDiagonal_transverse_pairing_eq_zero (B : CentralTwo → RegisterMatrix 2)
    (q : PauliLabel 4) (a : Fin 2)
    (ha : q (Fin.natAdd 2 a) = 1 ∨ q (Fin.natAdd 2 a) = 2) :
    (pauliObservable q *
      (Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).trace = 0 := by
  classical
  rw [blockDiagonal_trace_pairing]
  apply Finset.sum_eq_zero
  intro χ _
  have hblock : physicalBlock χ (pauliObservable q) = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    change (∏ b : Fin 4, singlePauli (q b) (blockIndex χ i b) (blockIndex χ j b)) = 0
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd 2 a)) ?_
    simp only [blockIndex, Fin.append_right]
    change singlePauli (q (Fin.natAdd 2 a))
      ((ZMod.finEquiv 2).symm (χ a)) ((ZMod.finEquiv 2).symm (χ a)) = 0
    rcases ha with ha | ha <;> rw [ha] <;> simp [singlePauli]
  rw [hblock, zero_mul, Matrix.trace_zero]

end PauliTomography

#print axioms PauliTomography.physicalBlock_observable
#print axioms PauliTomography.observable_cross_block_eq_zero
#print axioms PauliTomography.physicalBlock_coordinate
#print axioms PauliTomography.physicalBlock_walsh_recover
#print axioms PauliTomography.physicalBlock_walsh_missing
#print axioms PauliTomography.blockDiagonal_trace_pairing
#print axioms PauliTomography.blockDiagonal_observable_pairing
#print axioms PauliTomography.blockDiagonal_transverse_pairing_eq_zero
