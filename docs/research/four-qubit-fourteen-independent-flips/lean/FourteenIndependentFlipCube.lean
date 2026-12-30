import BinaryPauliMeasurementTransport
import FourteenStandardCoordinateCube
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

open Finset

namespace PauliTomography
namespace BasisCube

private theorem omittedLabels_image {n : ℕ} (e : PauliLabel n ≃ PauliLabel n)
    (S : Set (PauliLabel n)) : omittedLabels (e '' S) = (omittedLabels S).image e := by
  classical
  ext p
  rw [mem_omittedLabels, Finset.mem_image]
  constructor
  · intro h
    refine ⟨e.symm p, mem_omittedLabels.mpr ?_, e.apply_symm_apply p⟩
    intro hp
    exact h ⟨e.symm p, hp, e.apply_symm_apply p⟩
  · rintro ⟨q, hq, rfl⟩ ⟨r, hr, he⟩
    exact (mem_omittedLabels.mp hq) ((e.injective he) ▸ hr)

/-- At fourteen omissions, ten diagonal labels and four labels with
linearly independent binary flips admit no UDP/UDA separation. -/
theorem four_qubit_uda_fourteen_independent_flip_cube {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0)
    (hQ : LinearIndependent (ZMod 2) (fun i => pauliFlip (q i)))
    (hPart : omittedLabels S = D ∪ univ.image q) : pauliUDA S := by
  classical
  let B : Module.Basis (Fin 4) (ZMod 2) CubeVertex := basisOfPiSpaceOfLinearIndependent hQ
  let F := B.equivFun.symm
  let e := basisPauli F
  let S' := e '' S
  have hUDP' : pauliUDP S' := (pauliUDP_basis_iff F S).mpr hUDP
  have hCard' : (omittedLabels S').card = 14 := (omitted_card_image_eq e S).trans hcard
  have hD' : ∀ p ∈ D.image e, pauliFlip p = 0 := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    change pauliFlip (basisPauli F a) = 0
    rw [basisPauli_flip, hD a ha, map_zero]
  have hQ' (i : Fin 4) : pauliFlip (e (q i)) = cubeUnit i := by
    have hB : F (cubeUnit i) = pauliFlip (q i) := by
      change B.equivFun.symm (Pi.single i 1) = _
      rw [Basis.equivFun_symm_single]
      change (basisOfPiSpaceOfLinearIndependent hQ : Fin 4 → CubeVertex) i = _
      rw [coe_basisOfPiSpaceOfLinearIndependent]
    change pauliFlip (basisPauli F (q i)) = cubeUnit i
    rw [basisPauli_flip, ← hB, F.symm_apply_apply]
  have hPart' : omittedLabels S' = D.image e ∪ univ.image (fun i => e (q i)) := by
    change omittedLabels (e '' S) = _
    rw [omittedLabels_image, hPart, Finset.image_union, Finset.image_image]
    rfl
  exact (pauliUDA_basis_iff F S).mp
    (CubeCompletion.four_qubit_uda_fourteen_standard_coordinate_cube hUDP' hCard'
      (D.image e) (fun i => e (q i)) hD' hQ' hPart')

end BasisCube
end PauliTomography

#print axioms PauliTomography.BasisCube.four_qubit_uda_fourteen_independent_flip_cube
