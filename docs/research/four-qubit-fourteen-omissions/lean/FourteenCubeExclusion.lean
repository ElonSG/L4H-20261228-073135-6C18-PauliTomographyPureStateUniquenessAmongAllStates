import FourteenFrozenBoundary
import RankEightPauliEntries

open Finset Matrix

namespace PauliTomography

private theorem fourteen_cube_off_diagonal {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1)
    (D : Finset (PauliLabel 4)) (d : Fin 4 → PauliLabel 4)
    (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (hflip : ∀ i, pauliFlip (d i) = F (cubeUnit i))
    (hD : ∀ q ∈ D, pauliFlip q = 0)
    (hpart : omittedLabels S = D ∪ univ.image d)
    (x y : CubeVertex) (hne : x ≠ y) :
    let e := F.toEquiv.trans (binaryRegisterEquiv 4).symm
    H (e x) (e y) ≠ 0 ↔ ∃ i : Fin 4, y = x + cubeUnit i := by
  classical
  let e := F.toEquiv.trans (binaryRegisterEquiv 4).symm
  change H (e x) (e y) ≠ 0 ↔ ∃ i : Fin 4, y = x + cubeUnit i
  have hzero (q : PauliLabel 4) (hq : pauliFlip q = 0) :
      pauliObservable q (e x) (e y) = 0 := by
    by_contra! h
    have he := (pauliObservable_entry_ne_zero_iff q _ _).mp h
    change F y = F x + pauliFlip q at he
    rw [hq, add_zero] at he
    exact hne (F.injective he.symm)
  have hshift (i : Fin 4) :
      pauliObservable (d i) (e x) (e y) ≠ 0 ↔ y = x + cubeUnit i := by
    rw [pauliObservable_entry_ne_zero_iff]
    change F y = F x + pauliFlip (d i) ↔ _
    rw [hflip, ← F.map_add, F.injective.eq_iff]
  constructor
  · intro h
    by_contra! hn
    apply h
    rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro q hq
    rw [hpart, Finset.mem_union] at hq
    rcases hq with hd | hs
    · rw [Matrix.smul_apply, hzero q (hD q hd), smul_zero]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      rw [Matrix.smul_apply, not_not.mp (fun h => hn i ((hshift i).mp h)), smul_zero]
  · rintro ⟨i, hi⟩
    have hdi : d i ∈ omittedLabels S := by
      rw [hpart]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem d (mem_univ i))
    have he : H (e x) (e y) =
        ((observableCoordinate H (d i)).re : ℂ) • pauliObservable (d i) (e x) (e y) := by
      conv_lhs => rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
      rw [Finset.sum_eq_single_of_mem (d i) hdi]
      · rfl
      · intro q hq hqne
        rw [hpart, Finset.mem_union] at hq
        rcases hq with hd | hs
        · rw [Matrix.smul_apply, hzero q (hD q hd), smul_zero]
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
          have hji : j ≠ i := fun h => hqne (congrArg d h)
          have hz : pauliObservable (d j) (e x) (e y) = 0 := by
            by_contra h
            have hu := add_left_cancel (hi.symm.trans ((hshift j).mp h))
            have hj := congrFun hu j
            simp [cubeUnit, Pi.single_eq_of_ne hji] at hj
          rw [Matrix.smul_apply, hz, smul_zero]
    rw [he, smul_eq_mul, observableCoordinate_ofReal hH.1]
    exact mul_ne_zero (all_fourteen_kernel_coordinates_nonzero hUDP hcard hH hpos _ hdi)
      ((hshift i).mpr hi)

/-- The four independent off-diagonal shifts form a cube. If for
each shift at least one nonzero measured diagonal character is even
along it, the fourteen-omission family cannot separate UDP and UDA. -/
theorem four_qubit_uda_fourteen_cube_of_measured_chars {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    (D : Finset (PauliLabel 4)) (d : Fin 4 → PauliLabel 4)
    (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (hflip : ∀ i, pauliFlip (d i) = F (cubeUnit i))
    (hD : ∀ q ∈ D, pauliFlip q = 0)
    (hpart : omittedLabels S = D ∪ univ.image d)
    (hMeasured : ∀ i : Fin 4, ∃ w : CubeVertex,
      w ≠ 0 ∧ diagonalPauli w ∈ S ∧ cubeDot w (F (cubeUnit i)) = 0) : pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H, hH, hpos, _⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let e : CubeVertex ≃ QubitIndex 4 := F.toEquiv.trans (binaryRegisterEquiv 4).symm
  let dual (w : CubeVertex) : CubeVertex := fun i => cubeDot w (F (cubeUnit i))
  have hDot (w x : CubeVertex) : cubeDot (dual w) x = cubeDot w (F x) := by
    have hx : ∑ i, x i • cubeUnit i = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [cubeUnit]
      · intro i _ hi
        simp [cubeUnit, Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    let ℓ : CubeVertex →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun y => cubeDot w y
      map_add' := fun u v => by simp [cubeDot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [cubeDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
    have he := congrArg (fun y => ℓ (F y)) hx
    rw [map_sum, map_sum] at he
    simp_rw [map_smul, smul_eq_mul, mul_comm (x _)] at he
    exact he
  have hdual0 {w : CubeVertex} (hw : w ≠ 0) : dual w ≠ 0 := by
    intro h
    apply hw
    funext i
    have he := hDot w (F.symm (cubeUnit i))
    rw [h, F.apply_symm_apply] at he
    have hUnit : cubeDot w (cubeUnit i) = w i := by
      unfold cubeDot
      rw [Finset.sum_eq_single i]
      · simp [cubeUnit]
      · intro j _ hj
        simp [cubeUnit, Pi.single_eq_of_ne hj]
      · simp
    rw [hUnit] at he
    simpa [cubeDot] using he.symm
  let W := (univ.filter fun w : CubeVertex => w ≠ 0 ∧ diagonalPauli w ∈ S).image dual
  have hW : W.Nonempty := by
    obtain ⟨w, hw, hm, _⟩ := hMeasured 0
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _, hw, hm⟩)⟩
  have hW0 : (0 : CubeVertex) ∉ W := by
    intro hz
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hz
    exact hdual0 (Finset.mem_filter.mp hw).2.1 he
  have hWalsh (w : CubeVertex) (hw : w ∈ W) :
      (∑ x : CubeVertex, (if cubeDot w x = 0 then 1 else -1 : ℝ) * (H (e x) (e x)).re) = 0 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hh := hH.2.2 (diagonalPauli z) (Finset.mem_filter.mp hz).2.2
    rw [diagonalPauli_trace_mul, ← e.sum_comp] at hh
    have he := congrArg Complex.re hh
    rw [Complex.re_sum, Complex.zero_re] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
    have hχ (x : CubeVertex) : binaryWalsh z (binaryRegisterEquiv 4 (e x)) =
        (if cubeDot (dual z) x = 0 then 1 else -1 : ℝ) := by
      rw [binaryWalsh_eq_dot, hDot]
      rfl
    simpa only [hχ] using he
  have hDsub : D ⊆ omittedLabels S := by
    rw [hpart]
    exact Finset.subset_union_left
  have hDnonempty : D.Nonempty := by
    have hcount := Finset.card_union_le D (univ.image d)
    have hshift := Finset.card_image_le (s := (univ : Finset (Fin 4))) (f := d)
    rw [← hpart, hcard] at hcount
    simp only [Finset.card_univ, Fintype.card_fin] at hshift
    exact Finset.card_pos.mp (by omega)
  have hDnz : ∃ x, (H (e x) (e x)).re ≠ 0 := by
    by_contra! hz
    obtain ⟨q, hq⟩ := hDnonempty
    have hn := all_fourteen_kernel_coordinates_nonzero hUDP hcard hH hpos q (hDsub hq)
    have hZ (i : QubitIndex 4) : H i i = 0 := by
      obtain ⟨x, rfl⟩ := e.surjective i
      have he : ((H (e x) (e x)).re : ℂ) = H (e x) (e x) := hH.1.coe_re_apply_self (e x)
      rw [hz x, Complex.ofReal_zero] at he
      exact he.symm
    apply hn
    unfold observableCoordinate
    rw [← diagonalPauli_of_flip_zero q (hD q hq), diagonalPauli_trace_mul]
    simp [hZ]
  have hCube (x y : CubeVertex) (hne : x ≠ y) :
      H (e x) (e y) ≠ 0 ↔ ∃ i : Fin 4, y = x + cubeUnit i :=
    fourteen_cube_off_diagonal hUDP hcard hH hpos D d F hflip hD hpart x y hne
  obtain ⟨_, i, _, _, hOdd⟩ :=
    rank_eight_cube_odd_measured H hH.1 hpos e W hW hW0 hH.2.1 hDnz hCube hWalsh
  obtain ⟨w, hw, hm, he⟩ := hMeasured i
  have ht := hOdd (dual w) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _, hw, hm⟩))
  exact zero_ne_one (he.symm.trans ht)

end PauliTomography

#print axioms PauliTomography.four_qubit_uda_fourteen_cube_of_measured_chars
