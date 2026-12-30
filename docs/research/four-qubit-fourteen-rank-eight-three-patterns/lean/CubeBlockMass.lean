import RankEightSpectralPrimitives
import FourteenThreeWalshRadius
import PrincipalBlockCoupling

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography
namespace CubeMass

private theorem positiveCount_eq_of_heq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    positiveCount hA = positiveCount hB := by subst B; rfl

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

theorem two_colour_blocks_not_one_positive_of_mass
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 × ι ≃ QubitIndex 4) (colour : ι → Bool) (H : RegisterMatrix 4)
    (hH : H.IsHermitian) (hTrace : H.trace = 0)
    (hCross : ∀ i j, i ≠ j → colour i = colour j → ∀ a b, H (e (a,i)) (e (b,j)) = 0)
    (t r : ι → ℝ) (R : ℝ) (hR : 0 < R) (hPos : ∀ i, 0 < r i)
    (hMax : ∀ i, r i ≤ R) (hMass : 4*R < ∑ i, r i)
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
  have hsum := block_trace_budget_of_total_radius r t P R hR.le hMax hMass hP hT hNeg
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

/-- Invertible couplings provide strictness even when some radii vanish
and the total is exactly four times the upper bound. -/
theorem two_colour_blocks_not_one_positive_with_couplings
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 × ι ≃ QubitIndex 4) (colour : ι → Bool) (H : RegisterMatrix 4)
    (hH : H.IsHermitian) (hTrace : H.trace = 0)
    (hCross : ∀ i j, i ≠ j → colour i = colour j → ∀ a b, H (e (a,i)) (e (b,j)) = 0)
    (hCoupling : ∀ i, ∃ j, (H.submatrix (fun a => e (a,j)) (fun b => e (b,i))).det ≠ 0)
    (t r : ι → ℝ) (R : ℝ) (hR : 0 < R) (hPos : ∀ i, 0 ≤ r i)
    (hMax : ∀ i, r i ≤ R) (hMass : 4*R ≤ ∑ i, r i)
    (hBlockTrace : ∀ i, (H.submatrix (fun a => e (a,i)) (fun a => e (a,i))).trace.re = 2 * t i)
    (hBlockDet : ∀ i, (H.submatrix (fun a => e (a,i)) (fun a => e (a,i))).det.re = (t i)^2 - (r i)^2) :
    positiveCount hH ≠ 1 := by
  classical
  intro hInertia
  let B (i : ι) := H.submatrix (fun a => e (a,i)) (fun a => e (a,i))
  let hB (i : ι) : (B i).IsHermitian := hH.submatrix _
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
    rw [Finset.card_image_of_injOn hInjective, Fintype.card_bool] at h
    exact h
  have hStrict (i : ι) : t i < r i := by
    by_contra! h
    have hBpsd : (B i).PosSemidef := by
      apply (hB i).posSemidef_iff_eigenvalues_nonneg.mpr
      intro j
      change 0 ≤ (hB i).eigenvalues j
      have hj : j = 0 ∨ j = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j
      rcases two_by_two_trace_radius (hB i) (t i) (r i) (hBlockTrace i) (hBlockDet i) with
        ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> rcases hj with rfl | rfl <;> linarith [hPos i]
    obtain ⟨j, hj⟩ := hCoupling i
    let E : Fin 2 ↪ QubitIndex 4 := ⟨fun a => e (a,i), fun a b h =>
      congrArg Prod.fst (e.injective h)⟩
    exact hj (FourteenDiamond.psd_principal_block_coupling_det_zero hH hInertia.le E
      (fun a => e (a,j)) hBpsd)
  have hNeg (i : ι) (hi : i ∉ P) : t i ≤ -r i := by
    have hn : positiveCount (hB i) = 0 := by
      by_contra! h
      exact hi (Finset.mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩)
    exact bound_radius_from_zero_positive (hB i) _ _ (hBlockTrace i) (hBlockDet i) hn
  have hSum : ∑ i, t i < 0 := by
    have hPart (f : ι → ℝ) := Finset.sum_sdiff (f := f) (Finset.subset_univ P)
    have hTop := Finset.sum_le_sum (s := P) (fun i _ => hMax i)
    rw [Finset.sum_const, nsmul_eq_mul] at hTop
    have hCard : (P.card : ℝ) ≤ 2 := by exact_mod_cast hP
    have hCap := hTop.trans (mul_le_mul_of_nonneg_right hCard hR.le)
    have hOther := Finset.sum_le_sum (s := univ \ P)
      (fun i hi => hNeg i (Finset.mem_sdiff.mp hi).2)
    rw [Finset.sum_neg_distrib] at hOther
    by_cases hSome : P.Nonempty
    · have hAllowed : (∑ i ∈ P, t i) < ∑ i ∈ P, r i := by
        obtain ⟨i, hi⟩ := hSome
        exact Finset.sum_lt_sum (fun i _ => (hStrict i).le) ⟨i, hi, hStrict i⟩
      linarith [hPart r, hPart t]
    · have hEmpty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSome
      simp [hEmpty] at hOther
      linarith
  have hz : ∑ i, 2 * t i = 0 := by
    have he := congrArg Complex.re hTrace
    unfold Matrix.trace at he
    rw [← e.sum_comp] at he
    rw [Fintype.sum_prod_type, Finset.sum_comm, Complex.re_sum] at he
    have hr (i : ι) : (∑ a : Fin 2, (H (e (a,i)) (e (a,i))).re) = 2 * t i := by
      change (∑ a : Fin 2, (B i a a).re) = 2 * t i
      rw [← Complex.re_sum]
      exact hBlockTrace i
    simpa only [Matrix.diag, Complex.re_sum, hr, Complex.zero_re] using he
  rw [← Finset.mul_sum] at hz
  linarith

end CubeMass
end PauliTomography

#print axioms PauliTomography.CubeMass.two_colour_blocks_not_one_positive_of_mass
#print axioms PauliTomography.CubeMass.two_colour_blocks_not_one_positive_with_couplings
