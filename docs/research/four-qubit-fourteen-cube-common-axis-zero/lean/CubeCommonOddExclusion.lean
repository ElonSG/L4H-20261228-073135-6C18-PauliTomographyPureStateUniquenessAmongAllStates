import CubeBlockMass
import CubeDiagonalWalsh
import FourteenWalshSignCoverage

open Finset Matrix

namespace PauliTomography
namespace CubeCompletion

/-- Four coordinate flips and a common odd measured coordinate cannot
give a UDP/UDA separation at the fourteen-omission boundary. The
coordinates are arranged so the common odd coordinate is zero. -/
theorem four_qubit_uda_fourteen_cube_common_odd_axis_zero {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    (D : Finset (PauliLabel 4)) (q : Fin 4 → PauliLabel 4)
    (hD : ∀ p ∈ D, pauliFlip p = 0) (hQ : ∀ i, pauliFlip (q i) = cubeUnit i)
    (hPart : omittedLabels S = D ∪ univ.image q)
    (hOdd : ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ S → w 0 = 1) : pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H, hH, hPos, _⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  have hId := identity_retained_at_fourteen hUDP hbad hcard
  let O := oddDiagonal D
  have hCard : O.card = 3 := actual_odd_diagonal_card hcard hId D q hD hQ hPart hOdd
  let e : Fin 3 ≃ O := (Fintype.equivFinOfCardEq ((Fintype.card_coe O).trans hCard)).symm
  let u := (observableCoordinate H (q 0)).re
  have hQ0 : q 0 ∈ omittedLabels S := by
    rw [hPart]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ 0))
  have hu : u ≠ 0 := by
    intro hz
    exact all_fourteen_kernel_coordinates_nonzero hUDP hcard hH hPos _ hQ0
      ((observableCoordinate_ofReal hH.1 _).symm.trans (by simp [u, hz]))
  let c (i : Fin 3) := (observableCoordinate H (e i).val).re
  let z (i : Fin 3) := tailBits (pauliPhase (e i).val)
  have hz : Function.Injective z := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    exact odd_phase_tail_injOn D hD (e i).property (e j).property h
  let d (a : Fin 2) (χ : CentralThree) := (H (registerIndex (a,χ)) (registerIndex (a,χ))).re
  let t (χ : CentralThree) := (d 0 χ + d 1 χ) / 2
  let v (χ : CentralThree) := (d 0 χ - d 1 χ) / 2
  let r (χ : CentralThree) := threeWalshBlockRadius u (v χ)
  have hv (χ : CentralThree) :
      v χ = c 0 * binaryWalsh (z 0) χ + c 1 * binaryWalsh (z 1) χ +
        c 2 * binaryWalsh (z 2) χ := by
    change ((H (registerIndex (0,χ)) (registerIndex (0,χ))).re -
      (H (registerIndex (1,χ)) (registerIndex (1,χ))).re) / 2 = _
    rw [cube_diagonal_difference hH D q hD hQ hPart, ← Finset.sum_attach, Finset.attach_eq_univ]
    let f (p : O) := (observableCoordinate H p.val).re * binaryWalsh (tailBits (pauliPhase p.val)) χ
    change (∑ p : O, f p) = _
    rw [← e.sum_comp f]
    change (∑ i : Fin 3, c i * binaryWalsh (z i) χ) = _
    simp [Fin.sum_univ_succ]
    ring
  have hRpos (χ : CentralThree) : 0 < r χ := by
    apply norm_pos_iff.mpr
    intro h
    exact hu (congrArg Complex.re h)
  have hRsq (χ : CentralThree) : r χ ^ 2 = u^2 + v χ ^ 2 := by
    change ‖(⟨u,v χ⟩ : ℂ)‖ ^ 2 = _
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    simp [Complex.normSq_apply, pow_two]
  obtain ⟨χmax, _, hMax⟩ := Finset.exists_max_image (univ : Finset CentralThree) r univ_nonempty
  have hMass : 4 * r χmax < ∑ χ, r χ := by
    have hp := walshThreeRadius_mass u (c 0) (c 1) (c 2) (z 0) (z 1) (z 2)
      (fun h => (by decide : (0 : Fin 3) ≠ 1) (hz h))
      (fun h => (by decide : (0 : Fin 3) ≠ 2) (hz h))
      (fun h => (by decide : (1 : Fin 3) ≠ 2) (hz h)) hu χmax
    change 4 * threeWalshBlockRadius u (c 0 * binaryWalsh (z 0) χmax +
      c 1 * binaryWalsh (z 1) χmax + c 2 * binaryWalsh (z 2) χmax) <
      ∑ χ, threeWalshBlockRadius u (c 0 * binaryWalsh (z 0) χ +
        c 1 * binaryWalsh (z 1) χ + c 2 * binaryWalsh (z 2) χ) at hp
    simpa only [← hv] using hp
  have hBlockTrace (χ : CentralThree) :
      (H.submatrix (fun a => registerIndex (a,χ)) (fun a => registerIndex (a,χ))).trace.re =
        2*t χ := by
    rw [Matrix.trace_fin_two, Complex.add_re]
    change d 0 χ + d 1 χ = 2 * ((d 0 χ + d 1 χ)/2)
    ring
  have hBlockDet (χ : CentralThree) :
      (H.submatrix (fun a => registerIndex (a,χ)) (fun a => registerIndex (a,χ))).det.re =
        (t χ)^2 - (r χ)^2 := by
    let i := registerIndex (0,χ)
    let j := registerIndex (1,χ)
    rw [Matrix.det_fin_two]
    change (H i i * H j j - H i j * H j i).re = _
    have h00 : (d 0 χ : ℂ) = H i i := hH.1.coe_re_apply_self i
    have h11 : (d 1 χ : ℂ) = H j j := hH.1.coe_re_apply_self j
    have h10 : H j i = star (H i j) :=
      (congrArg (fun A : RegisterMatrix 4 => A j i) hH.1.eq).symm
    have hsq : Complex.normSq (H i j) = u^2 :=
      cube_same_tail_off_diagonal hH D q hD hQ hPart χ
    have hm (w : ℂ) : (w * star w).re = Complex.normSq w := by
      simp [Complex.mul_re, Complex.normSq_apply]
    rw [← h00, ← h11, h10, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      hm, hsq, hRsq]
    change d 0 χ * d 1 χ - u^2 =
      ((d 0 χ + d 1 χ)/2)^2 - (u^2 + ((d 0 χ - d 1 χ)/2)^2)
    ring
  exact CubeMass.two_colour_blocks_not_one_positive_of_mass registerIndex blockColour H hH.1 hH.2.1
    (cube_zero_cross_of_colour hH D q hD hQ hPart) t r (r χmax) (hRpos _) hRpos
    (fun χ => hMax χ (mem_univ _)) hMass hBlockTrace hBlockDet hPos

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.four_qubit_uda_fourteen_cube_common_odd_axis_zero
