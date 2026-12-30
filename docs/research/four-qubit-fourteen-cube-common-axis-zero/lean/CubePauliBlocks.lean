import CubeSurvivorAudit
import FourteenFrozenBoundary

open Finset Matrix

namespace PauliTomography
namespace CubeCompletion

def cubeBits : Fin 2 × CentralThree ≃ CubeVertex where
  toFun p := Fin.cases (ZMod.finEquiv 2 p.1) p.2
  invFun w := ((ZMod.finEquiv 2).symm (w 0), tailBits w)
  left_inv p := by
    apply Prod.ext
    · exact (ZMod.finEquiv 2).symm_apply_apply p.1
    · rfl
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    exact (ZMod.finEquiv 2).apply_symm_apply (w 0)

def registerIndex : Fin 2 × CentralThree ≃ QubitIndex 4 :=
  cubeBits.trans (binaryRegisterEquiv 4).symm

theorem index_bits (a : Fin 2) (χ : CentralThree) :
    binaryRegisterEquiv 4 (registerIndex (a,χ)) = cubeBits (a,χ) :=
  (binaryRegisterEquiv 4).apply_symm_apply _

theorem tail_bits_pair (a : Fin 2) (χ : CentralThree) :
    tailBits (cubeBits (a,χ)) = χ := rfl

theorem tail_unit_zero : tailBits (cubeUnit 0) = 0 := by
  funext j
  change cubeUnit 0 j.succ = 0
  rw [cubeUnit, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]

theorem tail_unit_succ (i : Fin 3) : tailBits (cubeUnit i.succ) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [tailBits, cubeUnit]
  · have h' : j.succ ≠ i.succ := fun he => h (Fin.succ_inj.mp he)
    simp [tailBits, cubeUnit, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem cubeUnit_index_injective : Function.Injective cubeUnit := by
  decide +kernel

theorem cubeUnit_ne_zero (i : Fin 4) : cubeUnit i ≠ 0 :=
  (show ∀ i : Fin 4, cubeUnit i ≠ 0 by decide +kernel) i

theorem first_shift_pair (χ : CentralThree) : cubeBits (1,χ) = cubeBits (0,χ) + cubeUnit 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (ZMod.finEquiv 2) 1 = (ZMod.finEquiv 2) 0 + cubeUnit 0 0
    decide
  · change χ j = χ j + cubeUnit 0 j.succ
    rw [cubeUnit, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]

theorem word_entry_normSq {n : ℕ} (q : PauliLabel n) (a b : QubitIndex n)
    (h : pauliObservable q a b ≠ 0) : Complex.normSq (pauliObservable q a b) = 1 := by
  have hsingle (p : Fin 4) (x y : Fin 2) (hp : singlePauli p x y ≠ 0) :
      Complex.normSq (singlePauli p x y) = 1 := by
    fin_cases p <;> fin_cases x <;> fin_cases y <;>
      norm_num [singlePauli, Complex.normSq_apply] at *
  change (∏ i, singlePauli (q i) (a i) (b i)) ≠ 0 at h
  change Complex.normSq (∏ i, singlePauli (q i) (a i) (b i)) = 1
  rw [map_prod]
  exact Finset.prod_eq_one (fun i hi => hsingle _ _ _ ((Finset.prod_ne_zero_iff.mp h) i hi))

def blockColour (χ : CentralThree) : Bool := decide ((∑ i, χ i) = (1 : ZMod 2))

theorem equalColour_eq_parity {χ ψ : CentralThree} (h : blockColour χ = blockColour ψ) :
    (∑ i, χ i) = ∑ i, ψ i :=
  (show ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b by decide) _ _ h

theorem cube_zero_cross_of_colour {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q)
    (χ ψ : CentralThree) (hne : χ ≠ ψ) (hColour : blockColour χ = blockColour ψ)
    (a b : Fin 2) : H (registerIndex (a,χ)) (registerIndex (b,ψ)) = 0 := by
  classical
  rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Matrix.smul_apply]
  suffices hz : pauliObservable p (registerIndex (a,χ)) (registerIndex (b,ψ)) = 0 by
    rw [hz, smul_zero]
  by_contra hneEntry
  have he := (pauliObservable_entry_ne_zero_iff _ _ _).mp hneEntry
  rw [index_bits, index_bits] at he
  have htail := congrArg tailBits he
  change ψ = χ + tailBits (pauliFlip p) at htail
  rw [hPart, Finset.mem_union] at hp
  rcases hp with hp | hp
  · rw [hD p hp, show tailBits (0 : CubeVertex) = 0 from rfl, add_zero] at htail
    exact hne htail.symm
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rw [hQ i] at htail
    revert htail
    refine Fin.cases ?_ (fun j hj => ?_) i
    · intro h
      rw [tail_unit_zero, add_zero] at h
      exact hne h.symm
    · rw [tail_unit_succ] at hj
      have hi := equalColour_eq_parity hColour
      rw [hj] at hi
      simp [Finset.sum_add_distrib] at hi

theorem cube_same_tail_off_diagonal {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q) (χ : CentralThree) :
    Complex.normSq (H (registerIndex (0,χ)) (registerIndex (1,χ))) =
      (observableCoordinate H (q 0)).re ^ 2 := by
  classical
  let i := registerIndex (0,χ)
  let j := registerIndex (1,χ)
  have hQ0 : q 0 ∈ omittedLabels S := by
    rw [hPart]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ 0))
  have hEntry (p : PauliLabel 4) : pauliObservable p i j ≠ 0 ↔ pauliFlip p = cubeUnit 0 := by
    rw [pauliObservable_entry_ne_zero_iff]
    change binaryRegisterEquiv 4 (registerIndex (1,χ)) =
      binaryRegisterEquiv 4 (registerIndex (0,χ)) + pauliFlip p ↔ _
    rw [index_bits, index_bits, first_shift_pair, add_left_cancel_iff, eq_comm]
  have hf : H i j = ((observableCoordinate H (q 0)).re : ℂ) * pauliObservable (q 0) i j := by
    conv_lhs => rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
    rw [Finset.sum_eq_single_of_mem _ hQ0]
    · rfl
    · intro p hp hp0
      have hz : pauliObservable p i j = 0 := by
        by_contra hne
        have ha := (hEntry p).mp hne
        rw [hPart, mem_union] at hp
        rcases hp with hd | hq
        · exact cubeUnit_ne_zero 0 (ha.symm.trans (hD p hd))
        · obtain ⟨k, _, rfl⟩ := mem_image.mp hq
          exact hp0 (congrArg q (cubeUnit_index_injective ((hQ k).symm.trans ha)))
      rw [Matrix.smul_apply, hz, smul_zero]
  change Complex.normSq (H i j) = _
  rw [hf, map_mul, word_entry_normSq _ _ _ ((hEntry _).mpr (hQ 0)), mul_one]
  simp [Complex.normSq_apply, pow_two]

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.cube_zero_cross_of_colour
#print axioms PauliTomography.CubeCompletion.cube_same_tail_off_diagonal
