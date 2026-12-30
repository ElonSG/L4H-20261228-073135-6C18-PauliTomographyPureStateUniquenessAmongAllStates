import FourteenIndependentFlipCube

open Finset

namespace PauliTomography
namespace BasisCube

private def shearBits (x : CubeVertex) : CubeVertex :=
  fun i => if i = 1 then x 1 + x 0 else x i

private theorem shearBits_involutive : Function.Involutive shearBits := by
  intro x
  funext i
  by_cases hi : i = 1
  · subst i
    simp [shearBits, show (0 : Fin 4) ≠ 1 by decide]
    rw [add_assoc, ← two_mul]
    simp [show (2 : ZMod 2) = 0 by decide]
  · simp [shearBits, hi]

/-- CNOT in the computational basis, with coordinate zero controlling
coordinate one. The other two coordinates are unchanged. -/
private def shear : CubeVertex ≃ₗ[ZMod 2] CubeVertex where
  toFun := shearBits
  invFun := shearBits
  left_inv := shearBits_involutive
  right_inv := shearBits_involutive
  map_add' x y := by
    funext i
    by_cases hi : i = 1
    · simp [shearBits, hi]
      abel
    · simp [shearBits, hi]
  map_smul' c x := by
    funext i
    by_cases hi : i = 1
    · simp [shearBits, hi, smul_eq_mul, mul_add]
    · simp [shearBits, hi]

private def yyWord : PauliLabel 4 := fun i => if i = 0 ∨ i = 1 then 2 else 0
private def xzWord : PauliLabel 4 := fun i => if i = 0 then 1 else if i = 1 then 3 else 0
private def zeroRow : QubitIndex 4 := fun _ => 0
private def firstColumn : QubitIndex 4 := fun i => if i = 0 then 1 else 0
private def oldColumn : QubitIndex 4 := fun i => if i = 0 ∨ i = 1 then 1 else 0

private theorem basisPauli_shear_yy : basisPauli shear yyWord = xzWord := by
  apply flipPhaseEquiv.injective
  apply Prod.ext
  · change pauliFlip (basisPauli shear yyWord) = pauliFlip xzWord
    rw [basisPauli_flip]
    decide +kernel
  · change pauliPhase (basisPauli shear yyWord) = pauliPhase xzWord
    rw [basisPauli_phase]
    decide +kernel

/-- A single matrix entry distinguishes the two possible signs for YY. -/
theorem cnot_yy_entry_values :
    basisRegister shear (pauliObservable yyWord) zeroRow firstColumn = -1 ∧
    pauliObservable xzWord zeroRow firstColumn = 1 := by
  have hRow : (basisRegisterIndex shear).symm zeroRow = zeroRow := by decide +kernel
  have hColumn : (basisRegisterIndex shear).symm firstColumn = oldColumn := by decide +kernel
  constructor
  · change pauliObservable yyWord ((basisRegisterIndex shear).symm zeroRow)
      ((basisRegisterIndex shear).symm firstColumn) = -1
    rw [hRow, hColumn]
    change (∏ i, singlePauli (yyWord i) (zeroRow i) (oldColumn i)) = -1
    rw [Fin.prod_univ_four]
    norm_num [singlePauli, yyWord, zeroRow, oldColumn, ← pow_two, Complex.I_sq]
  · change (∏ i, singlePauli (xzWord i) (zeroRow i) (firstColumn i)) = 1
    rw [Fin.prod_univ_four]
    norm_num [singlePauli, xzWord, zeroRow, firstColumn]

/-- The whole reindexed YY observable is the negative of the XZ observable. -/
theorem cnot_yy_is_negative_xz :
    basisRegister shear (pauliObservable yyWord) = -pauliObservable xzWord := by
  have hSigned := basisRegister_pauli shear yyWord
  rw [basisPauli_shear_yy] at hSigned
  rcases hSigned with h | h
  · have he := congrArg (fun A : RegisterMatrix 4 => A zeroRow firstColumn) h
    rw [cnot_yy_entry_values.1, cnot_yy_entry_values.2] at he
    norm_num at he
  · exact h

end BasisCube
end PauliTomography

#print axioms PauliTomography.BasisCube.cnot_yy_is_negative_xz
