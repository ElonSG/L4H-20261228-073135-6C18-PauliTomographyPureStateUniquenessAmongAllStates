import FourteenSparseFlipWalsh

open Finset

namespace PauliTomography
namespace SparsePauli

private def readCharacters : Finset CubeVertex :=
  insert (cubeUnit 0 + cubeUnit 1) (insert (cubeUnit 2 + cubeUnit 3) (univ.image cubeUnit))

private def offDiagonalWords : Finset (PauliLabel 4) :=
  insert (fun i => if i = 1 then 1 else if i = 2 then 3 else 0)
    (univ.image (fun i : Fin 4 => Pi.single i (1 : Fin 4)))

private def duplicateFlipOmissions : Finset (PauliLabel 4) :=
  (((univ.erase (0 : CubeVertex)) \ readCharacters).image diagonalPauli) ∪ offDiagonalWords

/-- The five off-diagonal words are the four coordinate X words and X₁Z₂.
The latter repeats the X₁ flip. -/
def duplicateFlipExample : Set (PauliLabel 4) := {q | q ∉ duplicateFlipOmissions}

private theorem duplicateFlipOmissions_eq :
    omittedLabels duplicateFlipExample = duplicateFlipOmissions := by
  classical
  ext q
  rw [mem_omittedLabels]
  exact not_not

private theorem duplicateFlips_eq :
    omittedFlips duplicateFlipExample = (univ : Finset (Fin 4)).image cubeUnit := by
  rw [omittedFlips, duplicateFlipOmissions_eq]
  decide +kernel

theorem duplicate_flip_example_counts :
    (omittedLabels duplicateFlipExample).card = 14 ∧
    ((omittedLabels duplicateFlipExample).filter (fun p => pauliFlip p = 0)).card = 9 ∧
    (omittedFlips duplicateFlipExample).card = 4 := by
  rw [duplicateFlipOmissions_eq, duplicateFlips_eq]
  decide +kernel

/-- The repeated flip is permitted, but none of the four displacement
directions is odd on all retained characters. -/
theorem duplicate_flip_example_udp_implies_uda
    (hUDP : pauliUDP duplicateFlipExample) : pauliUDA duplicateFlipExample := by
  classical
  by_contra hBad
  have hCard := duplicate_flip_example_counts.1
  have hFlipCard : (omittedFlips duplicateFlipExample).card ≤ 6 := by
    rw [duplicate_flip_example_counts.2.2]
    decide
  have hTriangle : ∀ u ∈ omittedFlips duplicateFlipExample, ∀ v ∈ omittedFlips duplicateFlipExample,
      u ≠ v → u+v ∉ omittedFlips duplicateFlipExample := by
    rw [duplicateFlips_eq]
    decide +kernel
  have hDiagOmitted : ∃ p ∈ omittedLabels duplicateFlipExample, pauliFlip p = 0 := by
    rw [duplicateFlipOmissions_eq]
    refine ⟨diagonalPauli (cubeUnit 0 + cubeUnit 2), ?_, diagonalPauli_flip _⟩
    decide +kernel
  have hMeasure : ∀ i : Fin 4, diagonalPauli (cubeUnit i) ∈ duplicateFlipExample := by
    change ∀ i : Fin 4, diagonalPauli (cubeUnit i) ∉ duplicateFlipOmissions
    decide +kernel
  have hW0 : ∀ i : Fin 4, cubeUnit i ≠ 0 := by decide +kernel
  let p : PauliLabel 4 := Pi.single 0 1
  have hUnique : ∃ q ∈ omittedLabels duplicateFlipExample, ∀ r ∈ omittedLabels duplicateFlipExample,
      pauliFlip r = pauliFlip q → r = q := by
    rw [duplicateFlipOmissions_eq]
    refine ⟨p, ?_, ?_⟩
    · decide +kernel
    · have h : ∀ q : PauliLabel 4, q ∈ duplicateFlipOmissions → pauliFlip q = pauliFlip p → q = p := by
        decide +kernel
      exact h
  obtain ⟨v, hv, hOdd⟩ := fourteen_separation_sparse_triangle_free_common_odd hUDP hBad hCard
    hFlipCard hTriangle hDiagOmitted ⟨cubeUnit 0, hW0 0, hMeasure 0⟩ hUnique
  rw [duplicateFlips_eq] at hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  let j := if i = 0 then (1 : Fin 4) else 0
  have hEven : ∀ k : Fin 4, cubeDot (cubeUnit (if k = 0 then 1 else 0)) (cubeUnit k) = 0 := by
    decide +kernel
  exact zero_ne_one ((hEven i).symm.trans (hOdd (cubeUnit j) (hW0 j) (hMeasure j)))

end SparsePauli
end PauliTomography

#print axioms PauliTomography.SparsePauli.duplicate_flip_example_counts
#print axioms PauliTomography.SparsePauli.duplicate_flip_example_udp_implies_uda
