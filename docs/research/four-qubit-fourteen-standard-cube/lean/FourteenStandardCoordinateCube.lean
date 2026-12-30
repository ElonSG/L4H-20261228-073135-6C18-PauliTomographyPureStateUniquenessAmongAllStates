import QubitPermutationTransport
import CubeCommonOddExclusion
import FourteenCubeExclusion

open Finset

namespace PauliTomography
namespace CubeCompletion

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

private theorem permute_cubeUnit (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    permuteQubitWords σ (cubeUnit i) = cubeUnit (σ i) := by
  funext j
  change cubeUnit i (σ.symm j) = cubeUnit (σ i) j
  simp only [cubeUnit, Pi.single_apply, Equiv.symm_apply_eq]

private theorem permute_diagonalPauli (σ : Equiv.Perm (Fin 4)) (w : CubeVertex) :
    permuteQubitWords σ (diagonalPauli w) = diagonalPauli (permuteQubitWords σ w) := rfl

/-- The common odd coordinate may be any of the four coordinate directions. -/
theorem four_qubit_uda_fourteen_cube_common_odd_axis {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q) (k : Fin 4)
    (hOdd : ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ S → w k = 1) : pauliUDA S := by
  classical
  let σ := Equiv.swap k (0 : Fin 4)
  let e : PauliLabel 4 ≃ PauliLabel 4 := permuteQubitWords σ
  let S' := e '' S
  let D' := D.image e
  let q' (i : Fin 4) := e (q (σ.symm i))
  have hUDP' : pauliUDP S' := (pauliUDP_permute_qubits_iff σ S).mpr hUDP
  have hCard' : (omittedLabels S').card = 14 := (omitted_card_image_eq e S).trans hcard
  have hD' (p : PauliLabel 4) (hp : p ∈ D') : pauliFlip p = 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    change permuteQubitWords σ (pauliFlip a) = 0
    rw [hD a ha]
    rfl
  have hQ' (i : Fin 4) : pauliFlip (q' i) = cubeUnit i := by
    change permuteQubitWords σ (pauliFlip (q (σ.symm i))) = cubeUnit i
    rw [hQ, permute_cubeUnit, Equiv.apply_symm_apply]
  have hImage : (univ.image q).image e = univ.image q' := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
      refine ⟨σ i, ?_⟩
      change e (q (σ.symm (σ i))) = e (q i)
      rw [Equiv.symm_apply_apply]
    · rintro ⟨i, rfl⟩
      exact ⟨q (σ.symm i), ⟨σ.symm i, rfl⟩, rfl⟩
  have hPart' : omittedLabels S' = D' ∪ univ.image q' := by
    change omittedLabels (e '' S) = D.image e ∪ univ.image q'
    rw [omittedLabels_image, hPart, Finset.image_union, hImage]
  have hOdd' (w : CubeVertex) (hw : w ≠ 0) (hm : diagonalPauli w ∈ S') : w 0 = 1 := by
    let v : CubeVertex := permuteQubitWords σ.symm w
    have hv : permuteQubitWords σ v = w := by
      funext j
      change w (σ (σ.symm j)) = w j
      rw [Equiv.apply_symm_apply]
    have hv0 : v ≠ 0 := by
      intro hz
      apply hw
      rw [hz] at hv
      exact hv.symm
    have hvS : diagonalPauli v ∈ S := by
      obtain ⟨p, hp, he⟩ := hm
      have ha : e (diagonalPauli v) = diagonalPauli w := by
        change permuteQubitWords σ (diagonalPauli v) = _
        rw [permute_diagonalPauli, hv]
      exact (e.injective (he.trans ha.symm)) ▸ hp
    have h := hOdd v hv0 hvS
    change w (σ k) = 1 at h
    rwa [show σ k = 0 from Equiv.swap_apply_left k 0] at h
  exact (pauliUDA_permute_qubits_iff σ S).mp
    (four_qubit_uda_fourteen_cube_common_odd_axis_zero hUDP' hCard' D' q' hD' hQ' hPart' hOdd')

private theorem cubeDot_unit (w : CubeVertex) (i : Fin 4) : cubeDot w (cubeUnit i) = w i := by
  unfold cubeDot
  rw [Finset.sum_eq_single i]
  · simp [cubeUnit]
  · intro j _ hj
    simp [cubeUnit, Pi.single_eq_of_ne hj]
  · simp

/-- At fourteen omissions, ten diagonal labels together with four
standard coordinate flips admit no separation of the frozen predicates.
Every phase decoration of the four shifted labels is allowed. -/
theorem four_qubit_uda_fourteen_standard_coordinate_cube {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q) : pauliUDA S := by
  classical
  by_cases hEven : ∀ i : Fin 4, ∃ w : CubeVertex, w ≠ 0 ∧ diagonalPauli w ∈ S ∧ w i = 0
  · apply four_qubit_uda_fourteen_cube_of_measured_chars hUDP hcard D q
      (LinearEquiv.refl (ZMod 2) CubeVertex) hQ hD hPart
    intro i
    obtain ⟨w, hw, hm, hi⟩ := hEven i
    exact ⟨w, hw, hm, (cubeDot_unit w i).trans hi⟩
  · push Not at hEven
    obtain ⟨k, hk⟩ := hEven
    apply four_qubit_uda_fourteen_cube_common_odd_axis hUDP hcard D q hD hQ hPart k
    intro w hw hm
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (hk w hw hm)

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.four_qubit_uda_fourteen_cube_common_odd_axis
#print axioms PauliTomography.CubeCompletion.four_qubit_uda_fourteen_standard_coordinate_cube
