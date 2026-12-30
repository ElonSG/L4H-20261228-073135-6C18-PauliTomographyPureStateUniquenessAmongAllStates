import RankEightTripleRadius
import RankEightPauliCube

open Matrix Finset

set_option maxRecDepth 1024

namespace PauliTomography

private def oneIndex : Fin 2 ≃ QubitIndex 1 :=
  (Equiv.funUnique (Fin 1) (Fin 2)).symm

private def physicalIndex : Fin 2 × CentralThree ≃ QubitIndex 4 :=
  (Equiv.prodCongr oneIndex (Equiv.refl _)).trans singleActiveIndexEquiv

private def tail (q : PauliLabel 4) : CentralThree :=
  fun i => pauliPhase q i.succ

private theorem succ_eq_natAdd (i : Fin 3) : i.succ = Fin.natAdd 1 i := by
  apply Fin.ext
  simp [Nat.add_comm]

private theorem physicalIndex_tail (a : Fin 2) (χ : CentralThree) (i : Fin 3) :
    binaryRegisterEquiv 4 (physicalIndex (a,χ)) i.succ = χ i := by
  rw [succ_eq_natAdd]
  change ZMod.finEquiv 2
    (Fin.append (fun _ : Fin 1 => a) (fun j => (ZMod.finEquiv 2).symm (χ j)) (Fin.natAdd 1 i)) = _
  rw [Fin.append_right,RingEquiv.apply_symm_apply]

private theorem tail_diagonal_labels (q : PauliLabel 4)
    (h : ∀ i : Fin 3, pauliFlip q i.succ = 0) :
    singleActiveCentralLabel (fun _ => q 0) (tail q) = q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · nth_rw 1 [succ_eq_natAdd]
    change Fin.append (fun _ : Fin 1 => q 0) (fun j => if tail q j = 0 then (0 : Fin 4) else 3)
        (Fin.natAdd 1 j) = q j.succ
    rw [Fin.append_right]
    exact (show ∀ p : Fin 4, (letterBinary p).1 = 0 →
      (if (letterBinary p).2 = 0 then (0 : Fin 4) else 3) = p by decide) (q j.succ) (h j)

private theorem block_entry_diagonal_tail (q : PauliLabel 4)
    (hz : ∀ i : Fin 3, pauliFlip q i.succ = 0)
    (χ : CentralThree) (a b : Fin 2) :
    pauliObservable q (physicalIndex (a,χ)) (physicalIndex (b,χ)) =
      (binaryWalsh (tail q) χ : ℂ) * singlePauli (q 0) a b := by
  conv_lhs => rw [← tail_diagonal_labels q hz]
  change (∏ i : Fin (1+3), singlePauli (singleActiveCentralLabel (fun _ => q 0) (tail q) i)
    (Fin.append (fun _ : Fin 1 => a) (fun j => (ZMod.finEquiv 2).symm (χ j)) i)
    (Fin.append (fun _ : Fin 1 => b) (fun j => (ZMod.finEquiv 2).symm (χ j)) i)) = _
  rw [Fin.prod_univ_add]
  simp only [singleActiveCentralLabel,Fin.append_left,Fin.append_right,Fin.prod_univ_one]
  rw [mul_comm]
  congr 1
  unfold binaryWalsh
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h (a b : ZMod 2) :
      singlePauli (if a = 0 then 0 else 3) ((ZMod.finEquiv 2).symm b) ((ZMod.finEquiv 2).symm b) =
        (bitSign (a*b) : ℂ) := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b with rfl | rfl <;>
      norm_num [singlePauli,bitSign,show (ZMod.finEquiv 2).symm 0 = 0 by rfl,
        show (ZMod.finEquiv 2).symm 1 = 1 by rfl,show (1 : ZMod 2) ≠ 0 by decide]
  exact h _ _

private theorem block_entry_zero_of_different_tails (q : PauliLabel 4)
    (χ ψ : CentralThree) (a b : Fin 2)
    (h : ψ ≠ χ + (fun i : Fin 3 => pauliFlip q i.succ)) :
    pauliObservable q (physicalIndex (a,χ)) (physicalIndex (b,ψ)) = 0 := by
  by_contra! hn
  have he := (pauliObservable_entry_ne_zero_iff q _ _).mp hn
  refine h (funext fun i => ?_)
  have hh := congrFun he i.succ
  rwa [Pi.add_apply,physicalIndex_tail,physicalIndex_tail] at hh

private theorem singlePauli_identity_entry (a b : Fin 2) :
    singlePauli 0 a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
  simp [singlePauli,Matrix.one_apply]

private theorem regroup_three_pauli (p : Fin 3 → ActiveAxis) (c : Fin 3 → ℝ)
    (z : Fin 3 → CentralThree) (χ : CentralThree) (a b : Fin 2) :
    (∑ i, ((c i * binaryWalsh (z i) χ : ℝ) : ℂ) * singlePauli (p i).succ a b) =
      ∑ k, (tripleAxisCoefficient p c z χ k : ℂ) * singlePauli k.succ a b := by
  classical
  simp only [tripleAxisCoefficient,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (p i)]
  · simp
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),Complex.ofReal_zero,zero_mul]
  · simp

private theorem two_matrix_trace_det (B : Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℝ) (d : Fin 3 → ℝ)
    (h : ∀ a b, B a b = (t : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b +
      ∑ i : Fin 3, (d i : ℂ) * singlePauli i.succ a b) :
    B.trace.re = 2*t ∧ B.det.re = t^2 - ∑ i : Fin 3, (d i)^2 := by
  have hb0 := h 0 0
  have hb1 := h 0 1
  have hb2 := h 1 0
  have hb3 := h 1 1
  have hS (f : Fin 3 → ℂ) : (∑ i, f i) = f 0 + f 1 + f 2 := by simp [Fin.sum_univ_succ]; abel
  rw [hS] at hb0 hb1 hb2 hb3
  norm_num [singlePauli, Matrix.one_apply] at hb0 hb1 hb2 hb3
  constructor
  · rw [Matrix.trace_fin_two,hb0,hb3]
    simp [Complex.add_re]
    ring
  · have hd (f : Fin 3 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := by
      simp [Fin.sum_univ_succ]
      abel
    rw [Matrix.det_fin_two,hb0,hb1,hb2,hb3,hd]
    simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.I_re,Complex.I_im]
    ring

private theorem single_active_commutation (p q : PauliLabel 4)
    (hp : ∀ i : Fin 3, pauliFlip p i.succ = 0) (hq : ∀ i : Fin 3, pauliFlip q i.succ = 0)
    (h : p 0 = 0 ∨ p 0 = q 0) : commutationPairing p q = 0 := by
  rw [commutationPairing_eq_binary]
  unfold frozenBinaryPairing
  rw [Fin.sum_univ_succ]
  have hz : (∑ i : Fin 3, ((frozenBinaryEquiv 4 p i.succ).1 * (frozenBinaryEquiv 4 q i.succ).2 +
      (frozenBinaryEquiv 4 p i.succ).2 * (frozenBinaryEquiv 4 q i.succ).1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change pauliFlip p i.succ * pauliPhase q i.succ + pauliPhase p i.succ * pauliFlip q i.succ = _
    simp [hp,hq]
  rw [hz,add_zero]
  change (letterBinary (p 0)).1 * (letterBinary (q 0)).2 +
    (letterBinary (p 0)).2 * (letterBinary (q 0)).1 = 0
  rcases h with h | h
  · rw [h]
    simp [letterBinary]
  · rw [h]
    exact (show ∀ x y : ZMod 2, x*y+y*x=0 by decide) _ _

private def centralUnit (i : Fin 3) : CentralThree := Pi.single i 1

private def sectorParity (χ : CentralThree) : ZMod 2 := ∑ i, χ i

private theorem sectorParity_add_unit (χ : CentralThree) (i : Fin 3) :
    sectorParity (χ+centralUnit i) = sectorParity χ + 1 := by
  simp [sectorParity,centralUnit,Finset.sum_add_distrib]

private theorem binary_no_add_one (x : ZMod 2) : x ≠ x+1 :=
  (show ∀ x : ZMod 2, x ≠ x+1 by decide) x

/-- Seven centre directions and a connected active triple cannot
support a one-positive witness once the three off-block shifts are a basis. -/
theorem rank_eight_aligned_seven_triple_no_one_positive {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hC : (omittedLabels S).card = 13)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (A J : Finset (PauliLabel 4))
    (hA : A ⊆ omittedLabels S) (hJ : J ⊆ omittedLabels S)
    (hAc : A.card = 7) (hJc : J.card = 3) (hDis : Disjoint A J)
    (hA0 : ∀ a ∈ A, a 0 = 0)
    (hTail0 : ∀ a ∈ A ∪ J, ∀ i : Fin 3, pauliFlip a i.succ = 0)
    (hAdj : ∀ a ∈ J, ∃ b ∈ J, commutationPairing a b ≠ 0) :
    positiveCount hH.1 ≠ 1 := by
  classical
  intro hInertia
  let C := A ∪ J
  have hCsub : C ⊆ omittedLabels S := Finset.union_subset hA hJ
  have hRemaining : ((omittedLabels S) \ C).card = 3 := by
    rw [Finset.card_sdiff_of_subset hCsub,hC,show C.card = 10 by
      rw [show C = A ∪ J from rfl,Finset.card_union_of_disjoint hDis,hAc,hJc]]
  let succEmb : Fin 3 ↪ Fin 4 := ⟨Fin.succ,Fin.succ_injective _⟩
  obtain ⟨off,B,hOff,hB⟩ := rank_eight_complement_flips_basis hRank succEmb C hTail0 hRemaining
  let F := B.equivFun.symm
  have hF (i : Fin 3) : F (centralUnit i) = B i := by
    apply B.equivFun.injective
    rw [B.equivFun.apply_symm_apply]
    ext j
    simp [centralUnit,Pi.single_apply,eq_comm]
  have hFlip (i : Fin 3) : (fun j : Fin 3 => pauliFlip (off i) j.succ) = F (centralUnit i) := by
    rw [hF]
    funext j
    exact (hB i j).symm
  have hPart : omittedLabels S = C ∪ univ.image off := by rw [hOff,Finset.union_sdiff_of_subset hCsub]
  have hAJP : omittedLabels S = (A ∪ J) ∪ univ.image off := hPart
  have hJoff : Disjoint (A ∪ J) (univ.image off) := by
    rw [hOff]
    rw [Finset.disjoint_left]
    exact fun _ hLeft hRight => (Finset.mem_sdiff.mp hRight).2 hLeft
  let V : Fin 3 ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hJc)).symm
  let q (i : Fin 3) := (V i).val
  have hq (i : Fin 3) : q i ∈ J := (V i).property
  have hq0 (i : Fin 3) : q i 0 ≠ 0 := by
    intro hz
    obtain ⟨b,hb,hNZ⟩ := hAdj _ (hq i)
    exact hNZ (single_active_commutation _ _ (hTail0 _ (mem_union_right _ (hq i)))
      (hTail0 _ (mem_union_right _ hb)) (Or.inl hz))
  let p (i : Fin 3) : ActiveAxis := ⟨(q i 0).val-1,by
    have hp := (q i 0).isLt
    omega⟩
  have hP (i : Fin 3) : (p i).succ = q i 0 := by
    apply Fin.ext
    have h : 0 < (q i 0).val := Nat.pos_of_ne_zero (fun h => hq0 i (Fin.ext h))
    change (q i 0).val - 1 + 1 = (q i 0).val
    omega
  let z (i : Fin 3) : CentralThree := tail (q i)
  have hInj : Function.Injective (fun i => (p i,z i)) := by
    intro i j h
    apply V.injective
    apply Subtype.ext
    change q i = q j
    rw [← tail_diagonal_labels (q i) (hTail0 _ (mem_union_right _ (hq i))),
      ← tail_diagonal_labels (q j) (hTail0 _ (mem_union_right _ (hq j))),← hP i,← hP j]
    have hp' : p i = p j := congrArg Prod.fst h
    have hz' : tail (q i) = tail (q j) := congrArg Prod.snd h
    rw [hp',hz']
  have hDiff : ∃ i j, p i ≠ p j := by
    obtain ⟨b,hb,hNZ⟩ := hAdj (q 0) (hq 0)
    obtain ⟨j,hj⟩ := V.surjective ⟨b,hb⟩
    have hqj : q j = b := congrArg Subtype.val hj
    refine ⟨0,j,fun he => hNZ ?_⟩
    rw [← hqj]
    have he' : q 0 0 = q j 0 := by rw [← hP 0,← hP j,he]
    exact single_active_commutation _ _ (hTail0 _ (mem_union_right _ (hq 0)))
      (hTail0 _ (mem_union_right _ (hq j))) (Or.inr he')
  let c (i : Fin 3) := (observableCoordinate H (q i)).re
  have hc (i : Fin 3) : c i ≠ 0 := by
    intro h
    have hNZ := all_thirteen_kernel_coordinates_nonzero hUDP hC hH hInertia _ (hJ (hq i))
    exact hNZ ((observableCoordinate_ofReal hH.1 _).symm.trans (by simp [c,h]))
  let t (χ : CentralThree) := ∑ a ∈ A, (observableCoordinate H a).re * binaryWalsh (tail a) χ
  let D (χ : CentralThree) := ∑ i, (tripleAxisCoefficient p c z χ i)^2
  have hBlock (χ : CentralThree) (a b : Fin 2) :
      H (physicalIndex (a,χ)) (physicalIndex (b,χ)) =
        (t χ : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b +
        ∑ i : Fin 3, (tripleAxisCoefficient p c z χ i : ℂ) * singlePauli i.succ a b := by
    rw [measurementKernel_eq_sum_omitted hH,Matrix.sum_apply,hAJP,Finset.sum_union hJoff,Finset.sum_union hDis]
    have hOffZero : (∑ q' ∈ univ.image off,
        (((observableCoordinate H q').re : ℂ) • pauliObservable q') (physicalIndex (a,χ)) (physicalIndex (b,χ))) = 0 := by
      apply Finset.sum_eq_zero
      intro q' hq'
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq'
      have hn : χ ≠ χ + fun j : Fin 3 => pauliFlip (off i) j.succ := by
        rw [hFlip]
        intro h
        have hZero : F (centralUnit i) = 0 := add_left_cancel (h.symm.trans (add_zero χ).symm)
        have hh := F.injective (hZero.trans F.map_zero.symm)
        have he := congrFun hh i
        simp [centralUnit] at he
      rw [Matrix.smul_apply,block_entry_zero_of_different_tails _ _ _ _ _ hn,smul_zero]
    rw [hOffZero,add_zero]
    congr 1
    · unfold t
      rw [Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q' hq' => ?_)
      rw [Matrix.smul_apply,block_entry_diagonal_tail _ (hTail0 _ (mem_union_left _ hq')),
        hA0 _ hq',singlePauli_identity_entry,Complex.ofReal_mul,smul_eq_mul,mul_assoc]
    · rw [← regroup_three_pauli]
      have hJexp : J = univ.image q := by
        ext a
        constructor
        · intro ha
          obtain ⟨i,hi⟩ := V.surjective ⟨a,ha⟩
          exact Finset.mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
        · rintro ha
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
          exact hq i
      rw [hJexp,Finset.sum_image (fun i _ j _ h => V.injective (Subtype.ext h))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.smul_apply,block_entry_diagonal_tail _ (hTail0 _ (mem_union_right _ (hq i))),
        hP,Complex.ofReal_mul,smul_eq_mul,mul_assoc]
  let colour (χ : CentralThree) := decide (sectorParity (F.symm χ) = 1)
  have hCross : ∀ χ ψ, χ ≠ ψ → colour χ = colour ψ → ∀ a b,
      H (physicalIndex (a,χ)) (physicalIndex (b,ψ)) = 0 := by
    intro χ ψ hn hPar a b
    have hSame : sectorParity (F.symm χ) = sectorParity (F.symm ψ) :=
      (show ∀ x y : ZMod 2, decide (x = 1) = decide (y = 1) → x = y by decide) _ _ hPar
    rw [measurementKernel_eq_sum_omitted hH,Matrix.sum_apply,hAJP]
    apply Finset.sum_eq_zero
    intro q' hq'
    rcases Finset.mem_union.mp hq' with hq' | hq'
    · have he : ψ ≠ χ + fun i : Fin 3 => pauliFlip q' i.succ := by
        rw [show (fun i : Fin 3 => pauliFlip q' i.succ) = 0 from funext (hTail0 _ hq'),add_zero]
        exact Ne.symm hn
      rw [Matrix.smul_apply,block_entry_zero_of_different_tails _ _ _ _ _ he,smul_zero]
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq'
      have he : ψ ≠ χ + fun j : Fin 3 => pauliFlip (off i) j.succ := by
        rw [hFlip]
        intro h
        have hh := congrArg F.symm h
        rw [F.symm.map_add,F.symm_apply_apply] at hh
        rw [hh,sectorParity_add_unit] at hSame
        exact binary_no_add_one _ hSame
      rw [Matrix.smul_apply,block_entry_zero_of_different_tails _ _ _ _ _ he,smul_zero]
  obtain ⟨R,hR,hDpos,hDupper,hMost⟩ := rank_eight_triple_radius p c z hc hDiff hInj
  let r (χ : CentralThree) := Real.sqrt (D χ)
  have hUpper (χ : CentralThree) : r χ ≤ Real.sqrt R := Real.sqrt_le_sqrt (hDupper χ)
  have hCnt : 4 ≤ (univ.filter fun χ => r χ = Real.sqrt R).card := by
    have hIncl : (univ.filter fun χ => D χ = R) ⊆ (univ.filter fun χ => r χ = Real.sqrt R) := by
      intro χ hχ
      exact Finset.mem_filter.mpr ⟨mem_univ _, congrArg Real.sqrt (Finset.mem_filter.mp hχ).2⟩
    exact hMost.trans (Finset.card_le_card hIncl)
  have hB' (χ : CentralThree) := two_matrix_trace_det
    (H.submatrix (fun a => physicalIndex (a,χ)) (fun a => physicalIndex (a,χ)))
    (t χ) (tripleAxisCoefficient p c z χ) (hBlock χ)
  have hDet (χ : CentralThree) : (H.submatrix (fun a => physicalIndex (a,χ))
        (fun a => physicalIndex (a,χ))).det.re = (t χ)^2 - (r χ)^2 := by
    rw [(hB' χ).2,Real.sq_sqrt (hDpos χ).le]
  exact eight_sparse_blocks_not_one_positive (by decide) physicalIndex colour H hH.1 hH.2.1 hCross
    t r (Real.sqrt R) (Real.sqrt_pos.mpr hR) (fun χ => Real.sqrt_pos.mpr (hDpos χ))
    hUpper hCnt (fun χ => (hB' χ).1) hDet hInertia

end PauliTomography

#print axioms PauliTomography.rank_eight_aligned_seven_triple_no_one_positive
