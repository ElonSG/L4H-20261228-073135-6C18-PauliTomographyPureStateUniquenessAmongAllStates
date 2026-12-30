import BlockDiagonalInertia
import SpectralSquareRigidity

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem positiveCount_eq_of_heq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    positiveCount hA = positiveCount hB := by subst B; rfl

/-- A principal submatrix cannot have more positive eigenvalues than the
original Hermitian register matrix. -/
theorem positiveCount_principal_le {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : RegisterMatrix n} (hH : H.IsHermitian) (e : ι → QubitIndex n)
    (hK : (H.submatrix e e).IsHermitian) : positiveCount hK ≤ positiveCount hH := by
  obtain ⟨P,N,hP,hN,hRank,hEq⟩ := exists_psd_parts_of_block hH
  have hP' := hP.submatrix e
  have hN' := hN.submatrix e
  have hEq' : H.submatrix e e = P.submatrix e e - N.submatrix e e := by
    rw [hEq]
    rfl
  rw [positiveCount_eq_of_heq hEq' hK (hP'.isHermitian.sub hN'.isHermitian),← hRank]
  exact (inertia_le_ranks_of_sub hP' hN').1.trans (Matrix.rank_submatrix_le _ _ _)

private theorem sum_radius_le_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r t : ι → ℝ) (P : Finset ι)
    (hT : ∀ i, t i ≤ r i)
    (hNeg : ∀ i ∉ P, t i ≤ -r i)
    (hs : (∑ i ∈ P, r i) < (∑ i ∈ univ \ P, r i)) :
    (∑ i, t i) < 0 := by
  classical
  have hp := Finset.sum_le_sum (s := P) (fun i _ => hT i)
  have hn := Finset.sum_le_sum (s := univ \ P) (fun i hi => hNeg i (mem_sdiff.mp hi).2)
  have hpart := Finset.sum_sdiff (f := t) (Finset.subset_univ P)
  rw [Finset.sum_neg_distrib] at hn
  linarith

/-- A trace budget for eight 2×2 blocks. If there are at most two
exceptional blocks and a positive largest radius occurs four times,
then all eight center scalars cannot sum to zero. -/
theorem eight_block_trace_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hSize : Fintype.card ι = 8)
    (r t : ι → ℝ) (P : Finset ι) (R : ℝ) (hR : 0 < R)
    (hPos : ∀ i, 0 < r i) (hMax : ∀ i, r i ≤ R)
    (hMost : 4 ≤ (univ.filter fun i => r i = R).card)
    (hP : P.card ≤ 2) (hT : ∀ i, t i ≤ r i) (hNeg : ∀ i ∉ P, t i ≤ -r i) :
    (∑ i, t i) < 0 := by
  classical
  let M : Finset ι := univ.filter fun i => r i = R
  let C := univ \ P
  let A := M \ P
  have hAC : A ⊆ C := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hC : C.card = 8 - P.card := by
    unfold C
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P),Finset.card_univ,hSize]
  have hleft : 2 ≤ A.card := by
    have hh : M.card ≤ A.card + P.card := Finset.card_le_card_sdiff_add_card
    change 4 ≤ M.card at hMost
    omega
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq hleft
  have hBC := hBA.trans hAC
  have hLeftSum : (∑ i ∈ B, r i) = 2 * R := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hBA hi)).1).2),
      Finset.sum_const,nsmul_eq_mul,hB]
    norm_num
  have hPSum : (∑ i ∈ P, r i) ≤ 2 * R := by
    have hh := Finset.sum_le_sum (s := P) (fun i _ => hMax i)
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hR.le)
  apply sum_radius_le_neg r t P hT hNeg
  change (∑ i ∈ P, r i) < ∑ i ∈ C, r i
  have hsize : 0 < (C \ B).card := by rw [Finset.card_sdiff_of_subset hBC]; omega
  have hSum := Finset.sum_pos (fun i (_ : i ∈ C \ B) => hPos i) (Finset.card_pos.mp hsize)
  have hpart := Finset.sum_sdiff (f := r) hBC
  linarith

private theorem two_by_two_trace_radius {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.IsHermitian)
    (t r : ℝ) (hTrace : D.trace.re = 2 * t) (hDet : D.det.re = t^2-r^2) :
    (hD.eigenvalues 0 = t+r ∧ hD.eigenvalues 1 = t-r) ∨
      (hD.eigenvalues 0 = t-r ∧ hD.eigenvalues 1 = t+r) := by
  have ht : 2*t = hD.eigenvalues 0 + hD.eigenvalues 1 := by
    rw [← hTrace,← Fin.sum_univ_two, hD.trace_eq_sum_eigenvalues]
    change (∑ i, (hD.eigenvalues i : ℂ)).re = _
    rw [Complex.re_sum]
    rfl
  have hd : t^2-r^2 = hD.eigenvalues 0 * hD.eigenvalues 1 := by
    rw [← hDet,hD.det_eq_prod_eigenvalues,Fin.prod_univ_two]
    change ((hD.eigenvalues 0 : ℂ) * (hD.eigenvalues 1 : ℂ)).re = _
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
  have hx : (hD.eigenvalues 0 - (t+r)) * (hD.eigenvalues 0 - (t-r)) = 0 := by
    nlinarith [congrArg (fun a => a * hD.eigenvalues 0) ht]
  rcases mul_eq_zero.mp hx with h | h
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

private theorem bound_radius_from_one_positive {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.IsHermitian)
    (t r : ℝ) (hR : 0 < r) (hTrace : D.trace.re = 2*t) (hDet : D.det.re = t^2-r^2)
    (hOne : positiveCount hD ≤ 1) : t ≤ r := by
  by_contra! h
  have hP : ∀ i, 0 < hD.eigenvalues i := by
    intro i
    have hi : i = 0 ∨ i = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i
    rcases two_by_two_trace_radius hD t r hTrace hDet with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
      rcases hi with rfl | rfl <;> linarith
  have hFull : positiveCount hD = 2 := by
    classical
    unfold positiveCount
    rw [Fintype.card_subtype,Finset.filter_eq_self.mpr (fun i _ => hP i),Finset.card_univ,Fintype.card_fin]
  omega

private theorem bound_radius_from_zero_positive {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.IsHermitian)
    (t r : ℝ) (hTrace : D.trace.re = 2*t) (hDet : D.det.re = t^2-r^2)
    (hNone : positiveCount hD = 0) : t ≤ -r := by
  by_contra! h
  have hP : ∃ i, 0 < hD.eigenvalues i := by
    rcases two_by_two_trace_radius hD t r hTrace hDet with ⟨h0,_⟩ | ⟨_,h1⟩
    · exact ⟨0,by linarith⟩
    · exact ⟨1,by linarith⟩
  obtain ⟨i,hi⟩ := hP
  have hp := Fintype.card_pos_iff.mpr (show Nonempty {j // 0 < hD.eigenvalues j} from ⟨⟨i,hi⟩⟩)
  change 0 < positiveCount hD at hp
  omega

private theorem two_block_positiveCount {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : Bool → Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : f false = A) (h1 : f true = B) (h : (blockDiagonal f).IsHermitian) :
    positiveCount h = positiveCount hA + positiveCount hB := by
  let hF (x : Bool) : (f x).IsHermitian := by cases x; exacts [h0.symm ▸ hA,h1.symm ▸ hB]
  have he := positiveCount_reindexed_blockDiagonal (Equiv.refl (Fin 2 × Bool)) f hF h
  change positiveCount h = ∑ i, positiveCount (hF i) at he
  rw [Fintype.sum_bool] at he
  have hf := positiveCount_eq_of_heq h0 (hF false) hA
  have ht := positiveCount_eq_of_heq h1 (hF true) hB
  omega

/-- If distinct blocks in the same colour class have zero cross entries,
each colour class can contain at most one block with a positive eigenvalue.
The radius and trace assumptions then exclude global positive inertia one. -/
theorem eight_sparse_blocks_not_one_positive
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hSize : Fintype.card ι = 8)
    (e : Fin 2 × ι ≃ QubitIndex 4) (colour : ι → Bool) (H : RegisterMatrix 4)
    (hH : H.IsHermitian) (hTrace : H.trace = 0)
    (hCross : ∀ i j, i ≠ j → colour i = colour j → ∀ a b, H (e (a,i)) (e (b,j)) = 0)
    (t r : ι → ℝ) (R : ℝ) (hR : 0 < R) (hPos : ∀ i, 0 < r i)
    (hMax : ∀ i, r i ≤ R) (hMost : 4 ≤ (univ.filter fun i => r i = R).card)
    (hBlockTrace : ∀ i, (H.submatrix (fun a => e (a,i)) (fun a => e (a,i))).trace.re = 2 * t i)
    (hBlockDet : ∀ i, (H.submatrix (fun a => e (a,i)) (fun a => e (a,i))).det.re = (t i)^2 - (r i)^2) :
    positiveCount hH ≠ 1 := by
  classical
  intro hInertia
  let B (i : ι) := H.submatrix (fun a => e (a,i)) (fun a => e (a,i))
  let hB (i : ι) : (B i).IsHermitian := hH.submatrix _
  have hOne (i : ι) : positiveCount (hB i) ≤ 1 := by
    simpa only [hInertia] using positiveCount_principal_le hH (fun a => e (a,i)) (hB i)
  let P := univ.filter fun i => 0 < positiveCount (hB i)
  have hInjective : Set.InjOn colour (P : Set ι) := by
    intro i hi j hj hEq
    by_contra hne
    let ℓ (x : Bool) := if x then j else i
    let E (x : Fin 2 × Bool) := e (x.1,ℓ x.2)
    let D := H.submatrix E E
    have hD : D.IsHermitian := hH.submatrix E
    let f (x : Bool) := B (ℓ x)
    have hBlock : D = blockDiagonal f := by
      ext ⟨a,b⟩ ⟨c,d⟩
      cases b <;> cases d
      · rfl
      · change H (e (a,i)) (e (c,j)) = _
        rw [hCross i j hne hEq]
        exact (blockDiagonal_apply_ne f a c (by decide)).symm
      · change H (e (a,j)) (e (c,i)) = _
        rw [hCross j i (Ne.symm hne) hEq.symm]
        exact (blockDiagonal_apply_ne f a c (by decide)).symm
      · rfl
    have hSpec := two_block_positiveCount (hB i) (hB j) f rfl rfl (hBlock ▸ hD)
    have htrans := positiveCount_eq_of_heq hBlock hD (hBlock ▸ hD)
    have hOneD := positiveCount_principal_le hH E hD
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega
  have hP : P.card ≤ 2 := by
    have h := Finset.card_le_univ (P.image colour)
    rw [Finset.card_image_of_injOn hInjective,Fintype.card_bool] at h
    exact h
  have hT (i : ι) : t i ≤ r i := bound_radius_from_one_positive (hB i) _ _ (hPos i)
    (hBlockTrace i) (hBlockDet i) (hOne i)
  have hNeg (i : ι) (hi : i ∉ P) : t i ≤ -r i := by
    have hn : positiveCount (hB i) = 0 := by
      by_contra! h
      exact hi (Finset.mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h⟩)
    exact bound_radius_from_zero_positive (hB i) _ _ (hBlockTrace i) (hBlockDet i) hn
  have hsum := eight_block_trace_budget hSize r t P R hR hPos hMax hMost hP hT hNeg
  have hz : ∑ i, 2 * t i = 0 := by
    have he := congrArg Complex.re hTrace
    unfold Matrix.trace at he
    rw [← e.sum_comp] at he
    rw [Fintype.sum_prod_type,Finset.sum_comm,Complex.re_sum] at he
    have hr (i : ι) : (∑ a : Fin 2, (H (e (a,i)) (e (a,i))).re) = 2 * t i := by
      change (∑ a : Fin 2, (B i a a).re) = _
      rw [← Complex.re_sum]
      exact hBlockTrace i
    simpa only [Matrix.diag,Complex.re_sum,hr,Complex.zero_re] using he
  rw [← Finset.mul_sum] at hz
  linarith

/-- If two nonadjacent coordinates have strictly positive diagonal and
zero cross entry, the original Hermitian matrix has at least two positive eigenvalues. -/
theorem two_positive_diagonal_have_nonzero_entry {n : ℕ} {H : RegisterMatrix n}
    (hH : H.IsHermitian) (hInertia : positiveCount hH ≤ 1)
    (i j : QubitIndex n) (hi : 0 < (H i i).re) (hj : 0 < (H j j).re) : H i j ≠ 0 := by
  intro hZero
  have hi' : 0 < H i i := by
    rw [← hH.coe_re_apply_self i]
    exact Complex.zero_lt_real.mpr hi
  have hj' : 0 < H j j := by
    rw [← hH.coe_re_apply_self j]
    exact Complex.zero_lt_real.mpr hj
  let e : Fin 2 → QubitIndex n := ![i,j]
  let P := H.submatrix e e
  have hP : P.IsHermitian := hH.submatrix e
  have hz : H j i = 0 := by rw [← hH.eq,Matrix.conjTranspose_apply,hZero,star_zero]
  have he : P = diagonal fun k : Fin 2 => if k = 0 then H i i else H j j := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [P,e,Matrix.diagonal,hZero,hz]
  have hPos : P.PosDef := by
    rw [he]
    apply Matrix.PosDef.diagonal
    intro k
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with rfl | rfl <;> simp [hi',hj']
  have hCard : positiveCount hP = 2 := by
    classical
    unfold positiveCount
    rw [Fintype.card_subtype,Finset.filter_eq_self.mpr (fun k _ => hPos.eigenvalues_pos k),
      Finset.card_univ,Fintype.card_fin]
  have hle := positiveCount_principal_le hH e hP
  omega

private theorem principal_two_by_two_det {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (i j : ι) :
    (A.submatrix (![i,j] : Fin 2 → ι) ![i,j]).det.re =
      (A i i).re * (A j j).re - Complex.normSq (A i j) := by
  rw [Matrix.det_fin_two]
  change (A i i * A j j - A i j * A j i).re = _
  have hJi : A j i = star (A i j) := by
    exact (congrArg (fun M : Matrix ι ι ℂ => M j i) hA.eq).symm
  have hi : ((A i i).re : ℂ) = A i i := hA.coe_re_apply_self i
  have hj : ((A j j).re : ℂ) = A j j := hA.coe_re_apply_self j
  rw [hJi,Complex.sub_re,Complex.mul_re,Complex.mul_re,Complex.normSq_apply]
  have h1 : (A i i).im = 0 := (congrArg Complex.im hi).symm
  have h2 : (A j j).im = 0 := (congrArg Complex.im hj).symm
  rw [h1,h2]
  simp only [Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem posSemidef_column_eq_zero_of_diagonal_eq_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {j : ι} (h : A j j = 0) (k : ι) : A k j = 0 := by
  have he : star (Pi.single j (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single j 1) = 0 := by
    simp [h]
  have hZero := hA.dotProduct_mulVec_zero_iff.mp he
  have hh := congrFun hZero k
  simpa [Matrix.mulVec_single_one] using hh

/-- For a one-positive Hermitian matrix, a zero diagonal coordinate
with zero cross entry to a positive diagonal coordinate has an all-zero
column. -/
theorem zero_column_of_nonadjacent_zero_diagonal {n : ℕ} {H : RegisterMatrix n}
    (hH : H.IsHermitian) (hInertia : positiveCount hH = 1)
    {i j : QubitIndex n} (hi : 0 < (H i i).re) (hj : H j j = 0) (hij : H i j = 0) :
    ∀ k, H k j = 0 := by
  obtain ⟨P,N,hP,hN,hRank,hEq⟩ := exists_psd_parts_of_block hH
  have hEntry (a b : QubitIndex n) : H a b = P a b - N a b := congrArg (fun M => M a b) hEq
  have hC : P i j = N i j := sub_eq_zero.mp ((hEntry i j).symm.trans hij)
  have hD : P j j = N j j := sub_eq_zero.mp ((hEntry j j).symm.trans hj)
  have hG : (N i i).re < (P i i).re := by
    rw [hEntry,Complex.sub_re] at hi
    linarith
  let e : Fin 2 → QubitIndex n := ![i,j]
  have hpRank : (P.submatrix e e).rank ≤ 1 :=
    (Matrix.rank_submatrix_le P e e).trans (hRank.trans hInertia).le
  have hpDet : (P.submatrix e e).det = 0 := by
    by_contra h
    have hr := Matrix.rank_of_det_ne_zero h
    rw [Fintype.card_fin] at hr
    omega
  have hNDet := (hN.submatrix e).det_nonneg
  have hnd : 0 ≤ (N.submatrix e e).det.re := (Complex.nonneg_iff.mp hNDet).1
  rw [principal_two_by_two_det hN.isHermitian i j] at hnd
  have hpd := congrArg Complex.re hpDet
  rw [principal_two_by_two_det hP.isHermitian i j,Complex.zero_re] at hpd
  rw [hC,hD] at hpd
  have hj' : (N j j).re = 0 := by
    have hNDiag : 0 ≤ (N j j).re := (Complex.nonneg_iff.mp hN.diag_nonneg).1
    by_contra h
    have hPos : 0 < (N j j).re := lt_of_le_of_ne hNDiag (Ne.symm h)
    have hh := mul_lt_mul_of_pos_right hG hPos
    linarith
  have hNz : N j j = 0 := by
    have hReal : ((N j j).re : ℂ) = N j j := hN.isHermitian.coe_re_apply_self j
    rw [← hReal,hj',Complex.ofReal_zero]
  intro k
  rw [hEntry,posSemidef_column_eq_zero_of_diagonal_eq_zero hP (hD.trans hNz),
    posSemidef_column_eq_zero_of_diagonal_eq_zero hN hNz,sub_zero]

end PauliTomography

#print axioms PauliTomography.positiveCount_principal_le
#print axioms PauliTomography.eight_block_trace_budget
#print axioms PauliTomography.eight_sparse_blocks_not_one_positive
#print axioms PauliTomography.two_positive_diagonal_have_nonzero_entry
#print axioms PauliTomography.zero_column_of_nonadjacent_zero_diagonal
