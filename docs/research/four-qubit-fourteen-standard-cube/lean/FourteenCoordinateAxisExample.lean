import FourteenStandardCoordinateCube
import CubeCommonOddExample

open Finset

namespace PauliTomography
namespace CubeCompletion

private def axisOneCharacters : Finset CubeVertex :=
  {cubeUnit 1, cubeUnit 0 + cubeUnit 1, cubeUnit 1 + cubeUnit 2,
    cubeUnit 1 + cubeUnit 3, cubeUnit 0 + cubeUnit 1 + cubeUnit 2 + cubeUnit 3}

private def axisOneOmittedDiagonals : Finset (PauliLabel 4) :=
  ((univ.erase (0 : CubeVertex)) \ axisOneCharacters).image diagonalPauli

private def axisOneShift (i : Fin 4) : PauliLabel 4 :=
  ((phaseFibre (cubeUnit i)).symm (cubeUnit i)).val

/-- A fourteen-omission family whose measured diagonal characters
are odd on coordinate one and whose four omitted shifts are Y labels. -/
def axisOneExample : Set (PauliLabel 4) :=
  {p | p ∉ axisOneOmittedDiagonals ∪ univ.image axisOneShift}

private theorem axisOneOmissions :
    omittedLabels axisOneExample = axisOneOmittedDiagonals ∪ univ.image axisOneShift := by
  classical
  ext p
  rw [mem_omittedLabels]
  exact not_not

theorem axis_one_example_has_fourteen_omissions :
    (omittedLabels axisOneExample).card = 14 := by
  rw [axisOneOmissions]
  decide +kernel

theorem axis_one_example_common_odd :
    (∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ axisOneExample → w 1 = 1) ∧
    ∃ w : CubeVertex, w ≠ 0 ∧ diagonalPauli w ∈ axisOneExample ∧ w 0 = 0 := by
  change (∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∉
      axisOneOmittedDiagonals ∪ univ.image axisOneShift → w 1 = 1) ∧
    ∃ w : CubeVertex, w ≠ 0 ∧ diagonalPauli w ∉
      axisOneOmittedDiagonals ∪ univ.image axisOneShift ∧ w 0 = 0
  decide +kernel

theorem axis_one_example_udp_implies_uda (h : pauliUDP axisOneExample) :
    pauliUDA axisOneExample := by
  apply four_qubit_uda_fourteen_cube_common_odd_axis h axis_one_example_has_fourteen_omissions
    axisOneOmittedDiagonals axisOneShift _ _ axisOneOmissions 1 axis_one_example_common_odd.1
  · intro p hp
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
    exact diagonalPauli_flip w
  · intro i
    exact ((phaseFibre (cubeUnit i)).symm (cubeUnit i)).property

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.axis_one_example_udp_implies_uda
