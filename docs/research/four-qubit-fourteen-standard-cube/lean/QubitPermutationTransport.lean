import Target
import Mathlib.LinearAlgebra.Matrix.Reindex

open Finset Matrix
open scoped ComplexOrder

namespace PauliTomography

/-- Move the tensor factor at coordinate `i` to coordinate `σ i`. -/
def permuteQubitWords {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) :
    (Fin n → α) ≃ (Fin n → α) where
  toFun p i := p (σ.symm i)
  invFun p i := p (σ i)
  left_inv p := by
    funext i
    exact congrArg p (σ.symm_apply_apply i)
  right_inv p := by
    funext i
    exact congrArg p (σ.apply_symm_apply i)

def permuteQubitRegister {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    RegisterMatrix n ≃ RegisterMatrix n :=
  Matrix.reindex (permuteQubitWords σ) (permuteQubitWords σ)

theorem observable_permute_qubits {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PauliLabel n) :
    pauliObservable (permuteQubitWords σ p) = permuteQubitRegister σ (pauliObservable p) := by
  ext x y
  change (∏ i : Fin n, singlePauli (p (σ.symm i)) (x i) (y i)) =
    ∏ i : Fin n, singlePauli (p i) (x (σ i)) (y (σ i))
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp σ (fun i => singlePauli (p (σ.symm i)) (x i) (y i))).symm

private theorem permute_register_trace {n : ℕ} (σ : Equiv.Perm (Fin n)) (H : RegisterMatrix n) :
    (permuteQubitRegister σ H).trace = H.trace := by
  change (∑ i : QubitIndex n, H ((permuteQubitWords σ).symm i) ((permuteQubitWords σ).symm i)) =
    ∑ i : QubitIndex n, H i i
  exact (permuteQubitWords σ).symm.sum_comp (fun i => H i i)

private theorem permute_register_mul {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A B : RegisterMatrix n) :
    permuteQubitRegister σ (A * B) = permuteQubitRegister σ A * permuteQubitRegister σ B :=
  (Matrix.submatrix_mul_equiv A B (permuteQubitWords σ).symm
    (permuteQubitWords σ).symm (permuteQubitWords σ).symm).symm

theorem registerState_permute_qubits_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ρ : RegisterMatrix n) : registerState (permuteQubitRegister σ ρ) ↔ registerState ρ := by
  have hPSD : (permuteQubitRegister σ ρ).PosSemidef ↔ ρ.PosSemidef := by
    let e : QubitIndex n ≃ QubitIndex n := permuteQubitWords σ
    constructor
    · intro h
      change (ρ.submatrix e.symm e.symm).PosSemidef at h
      have ht := h.submatrix e
      simp only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.symm_apply_apply] at ht
      exact Matrix.submatrix_id_id ρ ▸ ht
    · intro h
      exact h.submatrix e.symm
  unfold registerState
  rw [hPSD, permute_register_trace]

theorem registerPure_permute_qubits_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ρ : RegisterMatrix n) : registerPure (permuteQubitRegister σ ρ) ↔ registerPure ρ := by
  unfold registerPure
  rw [registerState_permute_qubits_iff, permuteQubitRegister, Matrix.rank_reindex]

theorem equalPauliData_permute_qubits_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (S : Set (PauliLabel n)) (ρ τ : RegisterMatrix n) :
    equalPauliData (permuteQubitWords σ '' S) (permuteQubitRegister σ ρ) (permuteQubitRegister σ τ) ↔
      equalPauliData S ρ τ := by
  have htrace (p : PauliLabel n) (H : RegisterMatrix n) :
      (pauliObservable (permuteQubitWords σ p) * permuteQubitRegister σ H).trace =
        (pauliObservable p * H).trace := by
    rw [observable_permute_qubits, ← permute_register_mul, permute_register_trace]
  constructor
  · intro h p hp
    simpa only [htrace] using h _ ⟨p, hp, rfl⟩
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa only [htrace] using h q hq

theorem pauliUDP_permute_qubits_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Set (PauliLabel n)) :
    pauliUDP (permuteQubitWords σ '' S) ↔ pauliUDP S := by
  let E := permuteQubitRegister σ
  constructor
  · intro h ρ τ hρ hτ hData
    apply E.injective
    exact h (E ρ) (E τ) ((registerPure_permute_qubits_iff σ ρ).mpr hρ)
      ((registerPure_permute_qubits_iff σ τ).mpr hτ) ((equalPauliData_permute_qubits_iff σ S ρ τ).mpr hData)
  · intro h ρ τ hρ hτ hData
    obtain ⟨ρ, rfl⟩ := E.surjective ρ
    obtain ⟨τ, rfl⟩ := E.surjective τ
    exact congrArg E (h ρ τ ((registerPure_permute_qubits_iff σ ρ).mp hρ)
      ((registerPure_permute_qubits_iff σ τ).mp hτ) ((equalPauliData_permute_qubits_iff σ S ρ τ).mp hData))

theorem pauliUDA_permute_qubits_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Set (PauliLabel n)) :
    pauliUDA (permuteQubitWords σ '' S) ↔ pauliUDA S := by
  let E := permuteQubitRegister σ
  constructor
  · intro h ρ τ hρ hτ hData
    apply E.injective
    exact h (E ρ) (E τ) ((registerPure_permute_qubits_iff σ ρ).mpr hρ)
      ((registerState_permute_qubits_iff σ τ).mpr hτ) ((equalPauliData_permute_qubits_iff σ S ρ τ).mpr hData)
  · intro h ρ τ hρ hτ hData
    obtain ⟨ρ, rfl⟩ := E.surjective ρ
    obtain ⟨τ, rfl⟩ := E.surjective τ
    exact congrArg E (h ρ τ ((registerPure_permute_qubits_iff σ ρ).mp hρ)
      ((registerState_permute_qubits_iff σ τ).mp hτ) ((equalPauliData_permute_qubits_iff σ S ρ τ).mp hData))

end PauliTomography

#print axioms PauliTomography.pauliUDP_permute_qubits_iff
#print axioms PauliTomography.pauliUDA_permute_qubits_iff
