import FourteenCubeExclusion

open Finset

namespace PauliTomography

private def measuredCharacters : Finset CubeVertex :=
  insert (cubeUnit 0 + cubeUnit 1) (univ.image cubeUnit)

private def omittedDiagonals : Finset (PauliLabel 4) :=
  ((univ.erase (0 : CubeVertex)) \ measuredCharacters).image diagonalPauli

private def omittedShift (i : Fin 4) : PauliLabel 4 := Pi.single i 1

/-- An explicit cube family that omits ten diagonal labels and the
four one-coordinate X labels. Its measured characters include the
four single-coordinate Z labels. -/
def fourteenCubeExample : Set (PauliLabel 4) :=
  {q | q ∉ omittedDiagonals ∪ univ.image omittedShift}

private theorem exampleOmissions :
    omittedLabels fourteenCubeExample = omittedDiagonals ∪ univ.image omittedShift := by
  classical
  ext q
  rw [mem_omittedLabels]
  exact not_not

theorem fourteen_cube_example_omission_count :
    (omittedLabels fourteenCubeExample).card = 14 := by
  rw [exampleOmissions]
  decide +kernel

theorem fourteen_cube_example_omits_zero_sum_four :
    ∃ z : Fin 4 ↪ CubeVertex, (∀ i, z i ≠ 0 ∧ diagonalPauli (z i) ∈
        omittedLabels fourteenCubeExample) ∧ (∑ i, z i) = 0 := by
  let z : Fin 4 → CubeVertex :=
    ![cubeUnit 0 + cubeUnit 2, cubeUnit 1 + cubeUnit 2,
      cubeUnit 0 + cubeUnit 3, cubeUnit 1 + cubeUnit 3]
  have hz : Function.Injective z := by decide +kernel
  refine ⟨⟨z, hz⟩, ?_, ?_⟩
  · change ∀ i : Fin 4, z i ≠ 0 ∧ diagonalPauli (z i) ∈ omittedLabels fourteenCubeExample
    rw [exampleOmissions]
    decide +kernel
  · change (∑ i : Fin 4, z i) = 0
    decide +kernel

theorem fourteen_cube_example_omits_anticommuting_pair :
    ∃ p ∈ omittedLabels fourteenCubeExample, ∃ q ∈ omittedLabels fourteenCubeExample,
      commutationPairing p q ≠ 0 := by
  rw [exampleOmissions]
  refine ⟨diagonalPauli (cubeUnit 0 + cubeUnit 2), ?_, omittedShift 0, ?_, ?_⟩
  all_goals decide +kernel

theorem fourteen_cube_example_udp_implies_uda (h : pauliUDP fourteenCubeExample) :
    pauliUDA fourteenCubeExample := by
  have hShift : ∀ i : Fin 4, pauliFlip (omittedShift i) = cubeUnit i := by decide +kernel
  have hD : ∀ q ∈ omittedDiagonals, pauliFlip q = 0 := by
    intro q hq
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hq
    exact diagonalPauli_flip w
  have hWitness : ∀ i : Fin 4, ∃ w : CubeVertex, w ≠ 0 ∧
      diagonalPauli w ∉ omittedDiagonals ∪ univ.image omittedShift ∧ cubeDot w (cubeUnit i) = 0 := by
    decide +kernel
  exact four_qubit_uda_fourteen_cube_of_measured_chars h fourteen_cube_example_omission_count
    omittedDiagonals omittedShift (LinearEquiv.refl (ZMod 2) CubeVertex)
    hShift hD exampleOmissions hWitness

end PauliTomography

#print axioms PauliTomography.fourteen_cube_example_udp_implies_uda
#print axioms PauliTomography.fourteen_cube_example_omits_zero_sum_four
#print axioms PauliTomography.fourteen_cube_example_omits_anticommuting_pair
