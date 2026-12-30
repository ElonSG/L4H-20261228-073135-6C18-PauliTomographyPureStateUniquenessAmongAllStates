import CubeCommonOddExclusion

open Finset

namespace PauliTomography
namespace CubeCompletion

def phaseFibre (flip : CubeVertex) : {q : PauliLabel 4 // pauliFlip q = flip} ≃ CubeVertex where
  toFun q := pauliPhase q.val
  invFun w := ⟨fun j => letterBinary.symm (flip j, w j), by
    funext j
    change (letterBinary (letterBinary.symm (flip j, w j))).1 = flip j
    rw [Equiv.apply_symm_apply]⟩
  left_inv q := by
    apply Subtype.ext
    funext j
    apply letterBinary.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (congrFun q.property j).symm rfl
  right_inv w := by
    funext j
    change (letterBinary (letterBinary.symm (flip j, w j))).2 = w j
    rw [Equiv.apply_symm_apply]

theorem fixed_flip_has_sixteen_pauli_labels (flip : CubeVertex) :
    Fintype.card {q : PauliLabel 4 // pauliFlip q = flip} = 16 :=
  (Fintype.card_congr (phaseFibre flip)).trans (by decide)

private def retainedChars : Finset CubeVertex :=
  {cubeUnit 0, cubeUnit 0 + cubeUnit 1, cubeUnit 0 + cubeUnit 2,
    cubeUnit 0 + cubeUnit 1 + cubeUnit 3, cubeUnit 0 + cubeUnit 1 + cubeUnit 2 + cubeUnit 3}

private def omittedDiags : Finset (PauliLabel 4) :=
  ((univ.erase (0 : CubeVertex)) \ retainedChars).image diagonalPauli

private def mixedPhaseShifts (i : Fin 4) : PauliLabel 4 :=
  ((phaseFibre (cubeUnit i)).symm (fun _ => 1)).val

/-- A former survivor with common odd axis zero and nonzero phase bits
on all four shifted labels. -/
def commonOddExample : Set (PauliLabel 4) :=
  {q | q ∉ omittedDiags ∪ univ.image mixedPhaseShifts}

private theorem commonOddExample_omissions :
    omittedLabels commonOddExample = omittedDiags ∪ univ.image mixedPhaseShifts := by
  classical
  ext p
  rw [mem_omittedLabels]
  exact not_not

theorem commonOddExample_omission_count : (omittedLabels commonOddExample).card = 14 := by
  rw [commonOddExample_omissions]
  decide +kernel

theorem commonOddExample_udp_implies_uda (h : pauliUDP commonOddExample) :
    pauliUDA commonOddExample := by
  apply four_qubit_uda_fourteen_cube_common_odd_axis_zero h commonOddExample_omission_count
    omittedDiags mixedPhaseShifts
  · intro p hp
    obtain ⟨w, _, rfl⟩ := mem_image.mp hp
    exact diagonalPauli_flip w
  · intro i
    exact ((phaseFibre (cubeUnit i)).symm (fun _ => 1)).property
  · exact commonOddExample_omissions
  · change ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∉
      omittedDiags ∪ univ.image mixedPhaseShifts → w 0 = 1
    decide +kernel

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.fixed_flip_has_sixteen_pauli_labels
#print axioms PauliTomography.CubeCompletion.commonOddExample_udp_implies_uda
