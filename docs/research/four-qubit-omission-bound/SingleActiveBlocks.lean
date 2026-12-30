import BinaryWalsh
import CentralBlockInertia

open Matrix Finset

namespace PauliTomography

abbrev CentralThree := CentralBits 3

def singleActiveCentralLabel (p : PauliLabel 1) (z : CentralThree) : PauliLabel 4 :=
  Fin.append p (fun a => if z a = 0 then 0 else 3)

def singleActiveIndex (χ : CentralThree) (i : QubitIndex 1) : QubitIndex 4 :=
  Fin.append i (fun a => (ZMod.finEquiv 2).symm (χ a))

def singleActiveIndexEquiv : QubitIndex 1 × CentralThree ≃ QubitIndex 4 where
  toFun x := singleActiveIndex x.2 x.1
  invFun i := (fun a => i (Fin.castAdd 3 a), fun a => ZMod.finEquiv 2 (i (Fin.natAdd 1 a)))
  left_inv := by
    rintro ⟨i,χ⟩
    apply Prod.ext
    · funext a
      exact Fin.append_left _ _ _
    · funext a
      change ZMod.finEquiv 2
        (Fin.append i (fun a => (ZMod.finEquiv 2).symm (χ a)) (Fin.natAdd 1 a)) = χ a
      rw [Fin.append_right, RingEquiv.apply_symm_apply]
  right_inv i := by
    funext a
    refine Fin.addCases (m := 1) (n := 3) ?_ ?_ a
    · intro b
      exact Fin.append_left _ _ _
    · intro b
      change Fin.append (fun c => i (Fin.castAdd 3 c))
        (fun c => (ZMod.finEquiv 2).symm (ZMod.finEquiv 2 (i (Fin.natAdd 1 c))))
        (Fin.natAdd 1 b) = i (Fin.natAdd 1 b)
      rw [Fin.append_right, RingEquiv.symm_apply_apply]

noncomputable def singleActiveBlock (χ : CentralThree) (H : RegisterMatrix 4) : RegisterMatrix 1 :=
  H.submatrix (singleActiveIndex χ) (singleActiveIndex χ)

noncomputable def singleActiveAssemble (B : CentralThree → RegisterMatrix 1) : RegisterMatrix 4 :=
  (Matrix.blockDiagonal B).submatrix singleActiveIndexEquiv.symm singleActiveIndexEquiv.symm

private theorem central_single_entry (z χ ψ : ZMod 2) :
    singlePauli (if z = 0 then 0 else 3) ((ZMod.finEquiv 2).symm χ) ((ZMod.finEquiv 2).symm ψ) =
      (if χ = ψ then (if z * χ = 0 then 1 else -1) else 0 : ℂ) := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : (ZMod.finEquiv 2).symm 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).symm 1 = 1 := rfl
  rcases hx z with rfl | rfl <;> rcases hx χ with rfl | rfl <;> rcases hx ψ with rfl | rfl <;>
    norm_num [singlePauli, h0, h1, show (1 : ZMod 2) ≠ 0 by decide]

private theorem physical_observable_diag (p : PauliLabel 1) (z χ : CentralThree) :
    singleActiveBlock χ (pauliObservable (singleActiveCentralLabel p z)) =
      (binaryWalsh z χ : ℂ) • pauliObservable p := by
  ext i j
  change (∏ a : Fin (1+3), singlePauli (singleActiveCentralLabel p z a)
    (singleActiveIndex χ i a) (singleActiveIndex χ j a)) = _
  rw [Fin.prod_univ_add]
  simp only [singleActiveCentralLabel, singleActiveIndex, Fin.append_left, Fin.append_right,
    central_single_entry, ite_true, Matrix.smul_apply, smul_eq_mul, pauliObservable, Matrix.of_apply]
  rw [mul_comm]
  unfold binaryWalsh bitSign
  rw [Complex.ofReal_prod]
  apply congrArg (fun x : ℂ => x * _)
  apply Finset.prod_congr rfl
  intro a _
  split <;> simp

private theorem physical_observable_off_diag (p : PauliLabel 1) (z : CentralThree)
    {χ ψ : CentralThree} (hne : χ ≠ ψ) (i j : QubitIndex 1) :
    pauliObservable (singleActiveCentralLabel p z) (singleActiveIndex χ i) (singleActiveIndex ψ j) = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ ψ a := by
    by_contra! h
    exact hne (funext h)
  change (∏ a : Fin (1+3), singlePauli (singleActiveCentralLabel p z a)
    (singleActiveIndex χ i a) (singleActiveIndex ψ j a)) = 0
  rw [Fin.prod_univ_add]
  simp only [singleActiveCentralLabel, singleActiveIndex, Fin.append_left, Fin.append_right,
    central_single_entry]
  exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (mem_univ a) (ite_eq_right ha)))

theorem singleActive_kernel_eq_assembled {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H)
    (hform : ∀ q ∉ S, ∃ p z, singleActiveCentralLabel p z = q) :
    H = singleActiveAssemble (fun χ => singleActiveBlock χ H) := by
  classical
  ext i j
  obtain ⟨⟨i,χ⟩,rfl⟩ := singleActiveIndexEquiv.surjective i
  obtain ⟨⟨j,ψ⟩,rfl⟩ := singleActiveIndexEquiv.surjective j
  simp only [singleActiveAssemble, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply']
  by_cases he : χ = ψ
  · subst ψ
    rw [ite_eq_left (show χ = χ from rfl)]
    rfl
  · rw [ite_eq_right he]
    have hentry := congrArg (fun M : RegisterMatrix 4 =>
      M (singleActiveIndexEquiv (i,χ)) (singleActiveIndexEquiv (j,ψ)))
      (measurementKernel_eq_sum_omitted hH)
    rw [hentry, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨p,z,rfl⟩ := hform q (mem_omittedLabels.mp hq)
    have hz : pauliObservable (singleActiveCentralLabel p z)
        (singleActiveIndexEquiv (i,χ)) (singleActiveIndexEquiv (j,ψ)) = 0 :=
      physical_observable_off_diag p z he i j
    rw [Matrix.smul_apply,hz,smul_zero]

theorem singleActive_trace (B : CentralThree → RegisterMatrix 1) :
    (singleActiveAssemble B).trace = ∑ χ, (B χ).trace := by
  classical
  unfold singleActiveAssemble
  rw [show ((Matrix.blockDiagonal B).submatrix singleActiveIndexEquiv.symm singleActiveIndexEquiv.symm).trace =
      (Matrix.blockDiagonal B).trace from Equiv.sum_comp singleActiveIndexEquiv.symm
        (fun i => Matrix.blockDiagonal B i i),
    Matrix.trace_blockDiagonal]

theorem singleActive_pairing (B : CentralThree → RegisterMatrix 1) (q : PauliLabel 4) :
    (pauliObservable q * singleActiveAssemble B).trace =
      ∑ χ, (singleActiveBlock χ (pauliObservable q) * B χ).trace := by
  classical
  have htr (A : RegisterMatrix 4) : (A.submatrix singleActiveIndexEquiv singleActiveIndexEquiv).trace = A.trace :=
    Equiv.sum_comp singleActiveIndexEquiv (fun i => A i i)
  rw [← htr (pauliObservable q * singleActiveAssemble B)]
  unfold singleActiveAssemble
  rw [Matrix.submatrix_mul _ _ _ _ _ singleActiveIndexEquiv.bijective]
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

theorem singleActive_central_pairing (B : CentralThree → RegisterMatrix 1)
    (p : PauliLabel 1) (z : CentralThree) :
    (pauliObservable (singleActiveCentralLabel p z) * singleActiveAssemble B).trace =
      ∑ χ, (binaryWalsh z χ : ℂ) * (pauliObservable p * B χ).trace := by
  rw [singleActive_pairing]
  simp only [physical_observable_diag, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem singleActive_transverse_pairing (B : CentralThree → RegisterMatrix 1)
    (q : PauliLabel 4) (a : Fin 3)
    (ha : q (Fin.natAdd 1 a) = 1 ∨ q (Fin.natAdd 1 a) = 2) :
    (pauliObservable q * singleActiveAssemble B).trace = 0 := by
  classical
  rw [singleActive_pairing]
  apply Finset.sum_eq_zero
  intro χ _
  have hblock : singleActiveBlock χ (pauliObservable q) = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    change (∏ b : Fin 4, singlePauli (q b) (singleActiveIndex χ i b) (singleActiveIndex χ j b)) = 0
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd 1 a)) ?_
    simp only [singleActiveIndex, Fin.append_right]
    change singlePauli (q (Fin.natAdd 1 a))
      ((ZMod.finEquiv 2).symm (χ a)) ((ZMod.finEquiv 2).symm (χ a)) = 0
    rcases ha with ha | ha <;> rw [ha] <;> simp [singlePauli]
  rw [hblock, zero_mul, Matrix.trace_zero]

end PauliTomography

#print axioms PauliTomography.singleActive_kernel_eq_assembled
#print axioms PauliTomography.singleActive_central_pairing
#print axioms PauliTomography.singleActive_transverse_pairing
