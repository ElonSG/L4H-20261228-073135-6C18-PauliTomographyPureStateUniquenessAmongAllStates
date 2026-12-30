import RankEightPauliEntries
import Mathlib.FieldTheory.Finite.Basic

open Matrix Finset

set_option maxRecDepth 1024

namespace PauliTomography

private theorem no_flip_iff_shift {S : Set (PauliLabel 4)}
    (S' : Finset (PauliLabel 4)) (shift : Fin 4 → PauliLabel 4)
    (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (hflip : ∀ i : Fin 4, pauliFlip (shift i) = F (cubeUnit i))
    (hD : ∀ q ∈ S', pauliFlip q = 0)
    (hPartition : omittedLabels S = S' ∪ univ.image shift)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hC : (omittedLabels S).card = 13)
    (hU : pauliUDP S) (hp : positiveCount hH.1 = 1) (x y : CubeVertex) (hne : x ≠ y) :
    H ((binaryRegisterEquiv 4).symm (F x)) ((binaryRegisterEquiv 4).symm (F y)) ≠ 0 ↔
      ∃ i : Fin 4, y = x + cubeUnit i := by
  classical
  let e : CubeVertex ≃ QubitIndex 4 := F.toEquiv.trans (binaryRegisterEquiv 4).symm
  have hF (i : Fin 4) : F (cubeUnit i) ≠ 0 := by
    intro h
    have hh := F.injective (h.trans F.map_zero.symm)
    have he := congrFun hh i
    simp [cubeUnit] at he
  have hzero (q : PauliLabel 4) (hq : pauliFlip q = 0) :
      pauliObservable q (e x) (e y) = 0 := by
    by_contra! h
    have he := (pauliObservable_entry_ne_zero_iff q _ _).mp h
    change F y = F x + pauliFlip q at he
    rw [hq,add_zero] at he
    exact hne (F.injective he.symm)
  have hShift (i : Fin 4) :
      pauliObservable (shift i) (e x) (e y) ≠ 0 ↔ y = x + cubeUnit i := by
    rw [pauliObservable_entry_ne_zero_iff]
    change F y = F x + pauliFlip (shift i) ↔ _
    rw [hflip,← F.map_add,F.injective.eq_iff]
  have hShift_inj : Function.Injective shift := by
    intro i j hh
    have he := F.injective ((hflip i).symm.trans ((congrArg pauliFlip hh).trans (hflip j)))
    by_contra! h
    have hz := congrFun he i
    simp [cubeUnit,Pi.single_eq_of_ne h] at hz
  change H (e x) (e y) ≠ 0 ↔ _
  constructor
  · intro h
    by_contra! hn
    apply h
    rw [measurementKernel_eq_sum_omitted hH,Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro q hq
    rw [hPartition,Finset.mem_union] at hq
    rcases hq with hd | hs
    · rw [Matrix.smul_apply,hzero q (hD q hd),smul_zero]
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      rw [Matrix.smul_apply,not_not.mp (fun h => hn i ((hShift i).mp h)),smul_zero]
  · rintro ⟨i,hi⟩
    have hsi : shift i ∈ omittedLabels S := by
      rw [hPartition]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem shift (mem_univ i))
    have hEq : H (e x) (e y) = ((observableCoordinate H (shift i)).re : ℂ) • pauliObservable (shift i) (e x) (e y) := by
      conv_lhs => rw [measurementKernel_eq_sum_omitted hH,Matrix.sum_apply]
      rw [Finset.sum_eq_single_of_mem (shift i) hsi]
      · rfl
      · intro q hq hne'
        rw [hPartition,Finset.mem_union] at hq
        rcases hq with hd | hs
        · rw [Matrix.smul_apply,hzero q (hD q hd),smul_zero]
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
          have hj : j ≠ i := fun h => hne' (congrArg shift h)
          have hNZ : pauliObservable (shift j) (e x) (e y) = 0 := by
            by_contra he
            have hOne := add_left_cancel (hi.symm.trans ((hShift j).mp he))
            have hz := congrFun hOne j
            simp [cubeUnit,Pi.single_eq_of_ne hj] at hz
          rw [Matrix.smul_apply,hNZ,smul_zero]
    rw [hEq,smul_eq_mul,observableCoordinate_ofReal hH.1]
    exact mul_ne_zero (all_thirteen_kernel_coordinates_nonzero hU hC hH hp _ hsi) ((hShift i).mpr hi)

/-- A diagonal nine-label pattern with four independent shifts reduces
to a seven-plus-three commuting support pattern. -/
theorem rank_eight_diagonal_nine_to_seven_triple {S : Set (PauliLabel 4)}
    (hU : pauliUDP S) (hC : (omittedLabels S).card = 13)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hP : positiveCount hH.1 = 1)
    (D : Finset (PauliLabel 4)) (hDcard : D.card = 9) (hD : ∀ q ∈ D, pauliFlip q = 0)
    (shift : Fin 4 → PauliLabel 4) (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex)
    (hFlip : ∀ i : Fin 4, pauliFlip (shift i) = F (cubeUnit i))
    (hPartition : omittedLabels S = D ∪ univ.image shift)
    (hIdentity : (0 : PauliLabel 4) ∈ S) :
    ∃ A J : Finset (PauliLabel 4), A ⊆ omittedLabels S ∧ J ⊆ omittedLabels S ∧
      A.card = 7 ∧ J.card = 3 ∧ Disjoint A J ∧
      (∀ a ∈ A, ∀ b ∈ A ∪ J, commutationPairing a b = 0) ∧
      (∀ a ∈ J, ∃ b ∈ J, commutationPairing a b ≠ 0) := by
  classical
  let E : CubeVertex ≃ QubitIndex 4 := F.toEquiv.trans (binaryRegisterEquiv 4).symm
  let measure : Finset CubeVertex := univ.filter fun w => w ≠ 0 ∧ diagonalPauli w ∈ S
  have hDiagOmit (w : CubeVertex) : diagonalPauli w ∈ omittedLabels S ↔ diagonalPauli w ∈ D := by
    constructor
    · intro h
      rw [hPartition,Finset.mem_union] at h
      rcases h with h | h
      · exact h
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        have he := hFlip i
        rw [hi,diagonalPauli_flip] at he
        have hz := F.injective (F.map_zero.trans he)
        have hh := congrFun hz i
        simp [cubeUnit] at hh
    · intro hw
      rw [hPartition]
      exact Finset.mem_union_left _ hw
  have hDSub : D ⊆ omittedLabels S := by
    rw [hPartition]
    exact Finset.subset_union_left
  have hPhaseNe (q : PauliLabel 4) (hq : q ∈ D) : pauliPhase q ≠ 0 := by
    intro h
    have he := diagonalPauli_of_flip_zero q (hD q hq)
    rw [h,diagonalPauli_zero] at he
    exact (mem_omittedLabels.mp (hDSub hq)) (he ▸ hIdentity)
  have hDPhase : (D.image pauliPhase).card = 9 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq he => phase_inj_of_no_flip p q (hD p hp) (hD q hq) he),hDcard]
  have hMcard : measure.card = 6 := by
    have hmu : measure = (univ.erase (0 : CubeVertex)) \ D.image pauliPhase := by
      ext w
      simp only [measure,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_filter,mem_univ,true_and,
        Finset.mem_image,not_exists,not_and,and_true]
      constructor
      · rintro ⟨hn,hm⟩
        refine ⟨hn,fun q hq he => ?_⟩
        have hh := diagonalPauli_of_flip_zero q (hD q hq)
        rw [he] at hh
        exact (mem_omittedLabels.mp (hDSub hq)) (hh ▸ hm)
      · rintro ⟨hn,hm⟩
        refine ⟨hn,?_⟩
        by_contra h
        have hd := (hDiagOmit w).mp (mem_omittedLabels.mpr h)
        exact hm _ hd (diagonalPauli_phase _)
    have hSub : D.image pauliPhase ⊆ univ.erase (0 : CubeVertex) := by
      rintro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_erase.mpr ⟨hPhaseNe q hq,mem_univ _⟩
    rw [hmu,Finset.card_sdiff_of_subset hSub,Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ,hDPhase,show Fintype.card CubeVertex = 16 by decide]
  have hHcube : ∀ x y, x ≠ y → (H (E x) (E y) ≠ 0 ↔ ∃ i : Fin 4, y = x + cubeUnit i) :=
    no_flip_iff_shift D shift F hFlip hD hPartition hH hC hU hP
  let dual (w : CubeVertex) : CubeVertex := fun i => cubeDot w (F (cubeUnit i))
  have hDot (w x : CubeVertex) : cubeDot (dual w) x = cubeDot w (F x) := by
    have hLin : ∀ x : CubeVertex, ∑ i, x i • cubeUnit i = x := by
      intro x
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [cubeUnit]
      · intro i _ hi
        simp [cubeUnit,Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    let ℓ : CubeVertex →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun x => cubeDot w x
      map_add' := by simp [cubeDot,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [cubeDot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    }
    have he := congrArg (fun y => ℓ (F y)) (hLin x)
    rw [map_sum,map_sum] at he
    simp_rw [map_smul,smul_eq_mul,mul_comm (x _)] at he
    exact he
  have dual_inj : Function.Injective dual := by
    intro a b he
    funext i
    let x := F.symm (cubeUnit i)
    have h := (hDot a x).symm.trans ((congrArg (fun d => cubeDot d x) he).trans (hDot b x))
    have hx : F x = cubeUnit i := F.apply_symm_apply _
    rw [hx] at h
    have hUnit (w : CubeVertex) : cubeDot w (cubeUnit i) = w i := by
      unfold cubeDot
      rw [Finset.sum_eq_single i]
      · simp [cubeUnit]
      · intro j _ hj
        simp [cubeUnit,Pi.single_eq_of_ne hj]
      · simp
    rwa [hUnit,hUnit] at h
  have dual_zero : dual 0 = 0 := by funext i; simp [dual,cubeDot]
  let W := measure.image dual
  have hWcard : W.card = 6 := by
    rw [show W = measure.image dual from rfl,Finset.card_image_of_injective _ dual_inj,hMcard]
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hW0 : (0 : CubeVertex) ∉ W := by
    intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hw).2.1 (dual_inj (he.trans dual_zero.symm))
  have hwSum (w : CubeVertex) (hw : w ∈ W) :
      (∑ x : CubeVertex,
        (if cubeDot w x = 0 then 1 else -1 : ℝ) * (H (E x) (E x)).re) = 0 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    have h := hH.2.2 (diagonalPauli z) (Finset.mem_filter.mp hz).2.2
    rw [diagonalPauli_trace_mul,← E.sum_comp] at h
    have he := congrArg Complex.re h
    rw [Complex.re_sum,Complex.zero_re] at he
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
    have hh (x : CubeVertex) : binaryWalsh z (binaryRegisterEquiv 4 (E x)) =
        (if cubeDot (dual z) x = 0 then 1 else -1 : ℝ) := by
      rw [binaryWalsh_eq_dot,hDot]
      rfl
    simpa only [hh] using he
  have hDnz : ∃ x, (H (E x) (E x)).re ≠ 0 := by
    by_contra! hn
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    have hO := all_thirteen_kernel_coordinates_nonzero hU hC hH hP q (hDSub hq)
    have hZ (i : QubitIndex 4) : H i i = 0 := by
      obtain ⟨x,rfl⟩ := E.surjective i
      have he : ((H (E x) (E x)).re : ℂ) = H (E x) (E x) := hH.1.coe_re_apply_self (E x)
      rw [hn x,Complex.ofReal_zero] at he
      exact he.symm
    apply hO
    unfold observableCoordinate
    rw [← diagonalPauli_of_flip_zero q (hD q hq),diagonalPauli_trace_mul]
    simp [hZ]
  obtain ⟨x,i,_,_,hOdd⟩ := rank_eight_cube_odd_measured H hH.1 hP E W hWne hW0 hH.2.1 hDnz hHcube hwSum
  have hMeasured (w : CubeVertex) (hw : w ∈ measure) : cubeDot w (F (cubeUnit i)) = 1 :=
    hOdd (dual w) (Finset.mem_image_of_mem _ hw)
  let even : Finset CubeVertex := univ.filter fun w => w ≠ 0 ∧ cubeDot w (F (cubeUnit i)) = 0
  let A := even.image diagonalPauli
  have hFne : F (cubeUnit i) ≠ 0 := by
    intro he
    have h := congrFun (F.injective (he.trans F.map_zero.symm)) i
    simp [cubeUnit] at h
  have hEvenCard : even.card = 7 := by
    have hFin : ∀ v : CubeVertex, v ≠ 0 →
      ((univ : Finset CubeVertex).filter (fun w => w ≠ 0 ∧ cubeDot w v = 0)).card = 7 := by decide
    exact hFin _ hFne
  have hACard : A.card = 7 := by
    rw [Finset.card_image_of_injective _ diagonalPauli_injective,hEvenCard]
  have hAD : A ⊆ D := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hw0,hDot0⟩ := (Finset.mem_filter.mp hw).2
    apply (hDiagOmit w).mp
    apply mem_omittedLabels.mpr
    intro hS
    have hwM : w ∈ measure := Finset.mem_filter.mpr ⟨mem_univ _,hw0,hS⟩
    exact zero_ne_one (hDot0.symm.trans (hMeasured w hwM))
  let odd := D \ A
  let J := insert (shift i) odd
  have hShiftO : shift i ∈ omittedLabels S := by
    rw [hPartition]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ i))
  have hShiftNot : shift i ∉ D := fun h => hFne ((hFlip i).symm.trans (hD _ h))
  have hOddCard : odd.card = 2 := by
    unfold odd
    rw [Finset.card_sdiff_of_subset hAD,hDcard,hACard]
  have hJCard : J.card = 3 := by
    unfold J
    rw [Finset.card_insert_of_notMem (fun h => hShiftNot (Finset.mem_sdiff.mp h).1),hOddCard]
  have hJsub : J ⊆ omittedLabels S := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hShiftO
    · exact hDSub ((Finset.mem_sdiff.mp hq).1)
  have hCommDiag (p q : PauliLabel 4) (hp : p ∈ D) (hq : q ∈ D) : commutationPairing p q = 0 := by
    rw [← diagonalPauli_of_flip_zero q (hD q hq),commutation_diagonalPauli]
    simp [hD p hp]
  have hCommShift (p : PauliLabel 4) (hp : p ∈ A) : commutationPairing (shift i) p = 0 := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    rw [commutation_diagonalPauli,hFlip]
    simpa only [cubeDot,mul_comm] using (Finset.mem_filter.mp hw).2.2
  have hAnti (p : PauliLabel 4) (hp : p ∈ odd) : commutationPairing (shift i) p ≠ 0 := by
    intro h
    obtain ⟨hpD,hpA⟩ := Finset.mem_sdiff.mp hp
    let w := pauliPhase p
    have hP := diagonalPauli_of_flip_zero p (hD p hpD)
    rw [← hP,commutation_diagonalPauli,hFlip] at h
    have hz : cubeDot w (F (cubeUnit i)) = 0 := by simpa only [cubeDot,mul_comm] using h
    have he : w ∈ even := Finset.mem_filter.mpr ⟨mem_univ _,hPhaseNe p hpD,hz⟩
    exact hpA (Finset.mem_image.mpr ⟨w,he,hP⟩)
  refine ⟨A,J,hAD.trans hDSub,hJsub,hACard,hJCard,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro q hq hqJ
    rcases Finset.mem_insert.mp hqJ with rfl | hqJ
    · exact hShiftNot (hAD hq)
    · exact (Finset.mem_sdiff.mp hqJ).2 hq
  · intro a ha b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hCommDiag a b (hAD ha) (hAD hb)
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [commutationPairing_symm]
        exact hCommShift a ha
      · exact hCommDiag a b (hAD ha) ((Finset.mem_sdiff.mp hb).1)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < odd.card by omega)
      exact ⟨p,Finset.mem_insert_of_mem hp,hAnti p hp⟩
    · exact ⟨shift i,Finset.mem_insert_self _ _,fun h => hAnti a ha ((commutationPairing_symm _ _).trans h)⟩

/-- An aligned independent set of nine omitted commuting labels gives
the seven-plus-three pattern after the cube argument. -/
theorem rank_eight_aligned_nine_to_seven_triple {S : Set (PauliLabel 4)}
    (hU : pauliUDP S) (hC : (omittedLabels S).card = 13)
    (hR : (omittedCommutationMatrix S).rank = 8)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hP : positiveCount hH.1 = 1)
    (D : Finset (PauliLabel 4)) (hDsub : D ⊆ omittedLabels S) (hDcard : D.card = 9)
    (hD : ∀ q ∈ D, pauliFlip q = 0) (hIdentity : (0 : PauliLabel 4) ∈ S) :
    ∃ A J : Finset (PauliLabel 4), A ⊆ omittedLabels S ∧ J ⊆ omittedLabels S ∧
      A.card = 7 ∧ J.card = 3 ∧ Disjoint A J ∧
      (∀ a ∈ A, ∀ b ∈ A ∪ J, commutationPairing a b = 0) ∧
      (∀ a ∈ J, ∃ b ∈ J, commutationPairing a b ≠ 0) := by
  classical
  have hT : ((omittedLabels S) \ D).card = 4 := by
    rw [Finset.card_sdiff_of_subset hDsub,hC,hDcard]
  obtain ⟨q,B,hq,hB⟩ := rank_eight_complement_flips_basis hR (Function.Embedding.refl _) D
    (fun p hp i => congrFun (hD p hp) i) hT
  let F := B.equivFun.symm
  have hF (i : Fin 4) : F (cubeUnit i) = B i := by
    apply B.equivFun.injective
    rw [B.equivFun.apply_symm_apply]
    ext j
    simp [cubeUnit,Pi.single_apply,eq_comm]
  have hFlip (i : Fin 4) : pauliFlip (q i) = F (cubeUnit i) := by
    rw [hF]
    funext j
    exact (hB i j).symm
  have hPart : omittedLabels S = D ∪ univ.image q := by
    rw [hq,Finset.union_sdiff_of_subset hDsub]
  exact rank_eight_diagonal_nine_to_seven_triple hU hC hH hP D hDcard hD q F hFlip hPart hIdentity

end PauliTomography

#print axioms PauliTomography.rank_eight_diagonal_nine_to_seven_triple
#print axioms PauliTomography.rank_eight_aligned_nine_to_seven_triple
