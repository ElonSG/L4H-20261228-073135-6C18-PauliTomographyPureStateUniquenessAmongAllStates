import CubePauliBlocks

open Finset Matrix

namespace PauliTomography
namespace CubeCompletion

def oddDiagonal (D : Finset (PauliLabel 4)) : Finset (PauliLabel 4) :=
  D.filter fun p => pauliPhase p 0 = 1

private theorem diagonal_shift_disjoint (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i) :
    Disjoint D (univ.image q) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hq
  exact cubeUnit_ne_zero i ((hQ i).symm.trans (hD (q i) hp))

theorem actual_odd_diagonal_card {S : Set (PauliLabel 4)}
    (hcard : (omittedLabels S).card = 14) (hId : (0 : PauliLabel 4) ∈ S)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q)
    (hOdd : ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ S → w 0 = 1) :
    (oddDiagonal D).card = 3 := by
  classical
  have hInject : Function.Injective q := by
    intro i j he
    exact cubeUnit_index_injective ((hQ i).symm.trans ((congrArg pauliFlip he).trans (hQ j)))
  have hDsub : D ⊆ omittedLabels S := hPart.symm ▸ Finset.subset_union_left
  have hDis := diagonal_shift_disjoint D q hD hQ
  have hDcard : D.card = 10 := by
    rw [hPart, Finset.card_union_of_disjoint hDis, Finset.card_image_of_injective _ hInject,
      Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let E : Finset CubeVertex := (univ.erase 0).filter fun w => w 0 = 0
  have hE : E.card = 7 := by decide +kernel
  have hEven : (D.filter fun p => pauliPhase p 0 = 0) = E.image diagonalPauli := by
    ext p
    constructor
    · intro hp
      have hpD := (mem_filter.mp hp).1
      have hp0 : pauliPhase p ≠ 0 := by
        intro he
        have he' := diagonalPauli_of_flip_zero p (hD p hpD)
        rw [he, diagonalPauli_zero] at he'
        exact (mem_omittedLabels.mp (hDsub hpD)) (he' ▸ hId)
      refine mem_image.mpr ⟨pauliPhase p, ?_, diagonalPauli_of_flip_zero p (hD p hpD)⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp0, mem_univ _⟩, (mem_filter.mp hp).2⟩
    · intro hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      have hw0 := (mem_erase.mp (mem_filter.mp hw).1).1
      have he := (mem_filter.mp hw).2
      have hx : diagonalPauli w ∈ omittedLabels S := by
        apply mem_omittedLabels.mpr
        intro hs
        exact zero_ne_one (he.symm.trans (hOdd w hw0 hs))
      rw [hPart, mem_union] at hx
      rcases hx with hx | hx
      · exact mem_filter.mpr ⟨hx, by rw [diagonalPauli_phase]; exact he⟩
      · obtain ⟨i, _, hi⟩ := mem_image.mp hx
        exact (cubeUnit_ne_zero i ((hQ i).symm.trans
          ((congrArg pauliFlip hi).trans (diagonalPauli_flip w)))).elim
  have hEvenCard : (D.filter fun p => pauliPhase p 0 = 0).card = 7 := by
    rw [hEven, Finset.card_image_of_injective _ diagonalPauli_injective, hE]
  have heq : oddDiagonal D = D \ (D.filter fun p => pauliPhase p 0 = 0) := by
    ext p
    simp only [oddDiagonal, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hp, hp1⟩
      exact ⟨hp, fun h => zero_ne_one (h.2.symm.trans hp1)⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (fun he => h ⟨hp,he⟩)⟩
  rw [heq, card_sdiff_of_subset (filter_subset _ _), hDcard, hEvenCard]

theorem odd_phase_tail_injOn (D : Finset (PauliLabel 4)) (hD : ∀ p ∈ D, pauliFlip p = 0) :
    Set.InjOn (fun p : PauliLabel 4 => tailBits (pauliPhase p)) (↑(oddDiagonal D)) := by
  intro p hp q hq he
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hq
  exact phase_inj_of_no_flip p q (hD p hp'.1) (hD q hq'.1)
    (tail_on_paired_axis_injective hp'.2 hq'.2 he)

private theorem walsh_paired_zero (w : CubeVertex) (χ : CentralThree) :
    binaryWalsh w (cubeBits (0,χ)) = binaryWalsh (tailBits w) χ := by
  unfold binaryWalsh
  rw [Fin.prod_univ_succ]
  change bitSign (w 0 * ZMod.finEquiv 2 0) * (∏ i, bitSign (w i.succ * χ i)) = _
  rw [show ZMod.finEquiv 2 0 = 0 by rfl, mul_zero]
  simp [bitSign, tailBits]

private theorem walsh_paired_one (w : CubeVertex) (χ : CentralThree) :
    binaryWalsh w (cubeBits (1,χ)) = bitSign (w 0) * binaryWalsh (tailBits w) χ := by
  unfold binaryWalsh
  rw [Fin.prod_univ_succ]
  change bitSign (w 0 * ZMod.finEquiv 2 1) * (∏ i, bitSign (w i.succ * χ i)) = _
  rw [show ZMod.finEquiv 2 1 = 1 by rfl, mul_one]
  rfl

private theorem cube_diagonal_entry {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q) (a : Fin 2) (χ : CentralThree) :
    (H (registerIndex (a,χ)) (registerIndex (a,χ))).re =
      ∑ p ∈ D, (observableCoordinate H p).re * binaryWalsh (pauliPhase p) (cubeBits (a,χ)) := by
  classical
  let i := registerIndex (a,χ)
  change (H i i).re = _
  conv_lhs => rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply, hPart,
    Finset.sum_union (diagonal_shift_disjoint D q hD hQ)]
  have hshift : (∑ p ∈ univ.image q,
      ((↑(observableCoordinate H p).re : ℂ) • pauliObservable p) i i) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    rw [Matrix.smul_apply, pauliObservable_diagonal_eq_zero_of_flip _ _
      (fun h => cubeUnit_ne_zero k ((hQ k).symm.trans h)), smul_zero]
  rw [hshift, add_zero, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Matrix.smul_apply, smul_eq_mul, pauliObservable_diagonal_of_no_flip _ _ (hD p hp)]
  change (((observableCoordinate H p).re : ℂ) *
    (binaryWalsh (pauliPhase p) (binaryRegisterEquiv 4 (registerIndex (a,χ))) : ℂ)).re = _
  rw [index_bits, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem cube_diagonal_difference {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q) (χ : CentralThree) :
    ((H (registerIndex (0,χ)) (registerIndex (0,χ))).re -
      (H (registerIndex (1,χ)) (registerIndex (1,χ))).re) / 2 =
      ∑ p ∈ oddDiagonal D, (observableCoordinate H p).re * binaryWalsh (tailBits (pauliPhase p)) χ := by
  classical
  rw [cube_diagonal_entry hH D q hD hQ hPart,
    cube_diagonal_entry hH D q hD hQ hPart, ← Finset.sum_sub_distrib, Finset.sum_div]
  unfold oddDiagonal
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [walsh_paired_zero, walsh_paired_one]
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (pauliPhase p 0) with h | h
  · simp [h, bitSign, show (0 : ZMod 2) ≠ 1 by decide]
  · simp [h, bitSign, show (1 : ZMod 2) ≠ 0 by decide]

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.actual_odd_diagonal_card
#print axioms PauliTomography.CubeCompletion.cube_diagonal_difference
