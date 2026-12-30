import PauliComputationalEntries
import BinaryComputationalBasis
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix
open scoped ComplexOrder

namespace PauliTomography
namespace BasisCube

/-- Reindex both matrix axes using the same binary change of coordinates. -/
def basisRegister (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) : RegisterMatrix 4 ≃ RegisterMatrix 4 :=
  Matrix.reindex (basisRegisterIndex F) (basisRegisterIndex F)

private theorem basisWalsh (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (w x : CubeVertex) :
    binaryWalsh (dualCharacter F w) x = binaryWalsh w (F x) := by
  rw [binaryWalsh_eq_dot, binaryWalsh_eq_dot]
  exact congrArg bitSign (dualCharacter_dot F w x)

/-- A binary coordinate change carries each frozen observable to the
transformed frozen observable with a single real sign. -/
theorem basisRegister_pauli (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (p : PauliLabel 4) :
    basisRegister F (pauliObservable p) = pauliObservable (basisPauli F p) ∨
    basisRegister F (pauliObservable p) = -pauliObservable (basisPauli F p) := by
  have hSquare : pauliEntryPhase p ^ 2 = pauliEntryPhase (basisPauli F p) ^ 2 := by
    rw [pauliEntryPhase_sq, pauliEntryPhase_sq, basisPauli_phase, basisPauli_flip,
      basisWalsh, F.apply_symm_apply]
  have hEntry (x y : QubitIndex 4) :
      basisRegister F (pauliObservable p) x y =
        if binaryRegisterEquiv 4 y = binaryRegisterEquiv 4 x + F.symm (pauliFlip p) then
          pauliEntryPhase p *
            (binaryWalsh (dualCharacter F (pauliPhase p)) (binaryRegisterEquiv 4 x) : ℂ)
        else 0 := by
    change pauliObservable p ((basisRegisterIndex F).symm x) ((basisRegisterIndex F).symm y) = _
    rw [pauli_observable_computational_entry, basisRegisterIndex_inv_bits,
      basisRegisterIndex_inv_bits, ← basisWalsh]
    have hFlip :
        F (binaryRegisterEquiv 4 y) = F (binaryRegisterEquiv 4 x) + pauliFlip p ↔
          binaryRegisterEquiv 4 y = binaryRegisterEquiv 4 x + F.symm (pauliFlip p) := by
      constructor
      · intro h
        simpa only [map_add, F.symm_apply_apply] using congrArg F.symm h
      · intro h
        simpa only [map_add, F.apply_symm_apply] using congrArg F h
    simp only [hFlip]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hSquare) with hPhase | hPhase
  · left
    ext x y
    rw [hEntry, pauli_observable_computational_entry, basisPauli_phase, basisPauli_flip, hPhase]
  · right
    ext x y
    change basisRegister F (pauliObservable p) x y = -pauliObservable (basisPauli F p) x y
    rw [hEntry, pauli_observable_computational_entry, basisPauli_phase, basisPauli_flip, hPhase]
    split <;> simp

private theorem basisRegister_trace (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (H : RegisterMatrix 4) : (basisRegister F H).trace = H.trace := by
  change (∑ i : QubitIndex 4, H ((basisRegisterIndex F).symm i) ((basisRegisterIndex F).symm i)) =
    ∑ i : QubitIndex 4, H i i
  exact (basisRegisterIndex F).symm.sum_comp (fun i => H i i)

private theorem basisRegister_mul (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (A B : RegisterMatrix 4) :
    basisRegister F (A * B) = basisRegister F A * basisRegister F B :=
  (Matrix.submatrix_mul_equiv A B (basisRegisterIndex F).symm
    (basisRegisterIndex F).symm (basisRegisterIndex F).symm).symm

theorem registerState_basis_iff (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (ρ : RegisterMatrix 4) : registerState (basisRegister F ρ) ↔ registerState ρ := by
  have hPSD : (basisRegister F ρ).PosSemidef ↔ ρ.PosSemidef := by
    let e := basisRegisterIndex F
    constructor
    · intro h
      change (ρ.submatrix e.symm e.symm).PosSemidef at h
      have ht := h.submatrix e
      simp only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.symm_apply_apply] at ht
      exact Matrix.submatrix_id_id ρ ▸ ht
    · intro h
      exact h.submatrix e.symm
  unfold registerState
  rw [hPSD, basisRegister_trace]

theorem registerPure_basis_iff (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (ρ : RegisterMatrix 4) : registerPure (basisRegister F ρ) ↔ registerPure ρ := by
  unfold registerPure
  rw [registerState_basis_iff, basisRegister, Matrix.rank_reindex]

theorem equalPauliData_basis_iff (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (S : Set (PauliLabel 4)) (ρ τ : RegisterMatrix 4) :
    equalPauliData (basisPauli F '' S) (basisRegister F ρ) (basisRegister F τ) ↔
      equalPauliData S ρ τ := by
  have hTrace (p : PauliLabel 4) (H : RegisterMatrix 4) :
      (basisRegister F (pauliObservable p) * basisRegister F H).trace =
        (pauliObservable p * H).trace := by
    rw [← basisRegister_mul, basisRegister_trace]
  have hData (p : PauliLabel 4) :
      ((pauliObservable (basisPauli F p) * basisRegister F ρ).trace =
        (pauliObservable (basisPauli F p) * basisRegister F τ).trace) ↔
      (pauliObservable p * ρ).trace = (pauliObservable p * τ).trace := by
    rw [← hTrace p ρ, ← hTrace p τ]
    rcases basisRegister_pauli F p with h | h
    · rw [h]
    · rw [h, neg_mul, neg_mul, Matrix.trace_neg, Matrix.trace_neg, neg_inj]
  constructor
  · intro h p hp
    exact (hData p).mp (h _ ⟨p, hp, rfl⟩)
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hData q).mpr (h q hq)

theorem pauliUDP_basis_iff (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (S : Set (PauliLabel 4)) :
    pauliUDP (basisPauli F '' S) ↔ pauliUDP S := by
  let E := basisRegister F
  constructor
  · intro h ρ τ hρ hτ hData
    apply E.injective
    exact h (E ρ) (E τ) ((registerPure_basis_iff F ρ).mpr hρ)
      ((registerPure_basis_iff F τ).mpr hτ) ((equalPauliData_basis_iff F S ρ τ).mpr hData)
  · intro h ρ τ hρ hτ hData
    obtain ⟨ρ, rfl⟩ := E.surjective ρ
    obtain ⟨τ, rfl⟩ := E.surjective τ
    exact congrArg E (h ρ τ ((registerPure_basis_iff F ρ).mp hρ)
      ((registerPure_basis_iff F τ).mp hτ) ((equalPauliData_basis_iff F S ρ τ).mp hData))

theorem pauliUDA_basis_iff (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (S : Set (PauliLabel 4)) :
    pauliUDA (basisPauli F '' S) ↔ pauliUDA S := by
  let E := basisRegister F
  constructor
  · intro h ρ τ hρ hτ hData
    apply E.injective
    exact h (E ρ) (E τ) ((registerPure_basis_iff F ρ).mpr hρ)
      ((registerState_basis_iff F τ).mpr hτ) ((equalPauliData_basis_iff F S ρ τ).mpr hData)
  · intro h ρ τ hρ hτ hData
    obtain ⟨ρ, rfl⟩ := E.surjective ρ
    obtain ⟨τ, rfl⟩ := E.surjective τ
    exact congrArg E (h ρ τ ((registerPure_basis_iff F ρ).mp hρ)
      ((registerState_basis_iff F τ).mp hτ) ((equalPauliData_basis_iff F S ρ τ).mp hData))

end BasisCube
end PauliTomography

#print axioms PauliTomography.BasisCube.basisRegister_pauli
#print axioms PauliTomography.BasisCube.pauliUDP_basis_iff
#print axioms PauliTomography.BasisCube.pauliUDA_basis_iff
