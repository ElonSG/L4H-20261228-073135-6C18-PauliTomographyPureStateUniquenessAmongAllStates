import CentralBlockShift

open Matrix Unitary Finset
open scoped ComplexOrder

namespace PauliTomography

theorem trace_re_eq_eigenvalue_sum {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian) :
    H.trace.re = ∑ i, hH.eigenvalues i := by
  rw [hH.trace_eq_sum_eigenvalues]
  exact Complex.re_sum _ _

theorem square_trace_re_eq_eigenvalue_square_sum {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian) :
    (H * H).trace.re = ∑ i, hH.eigenvalues i ^ 2 := by
  let U := hH.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (RegisterMatrix n) U
  let D := diagonal fun i => ((hH.eigenvalues i : ℝ) : ℂ)
  have hD : H = C D := hH.spectral_theorem
  have htr (M : RegisterMatrix n) : (C M).trace = M.trace := by
    unfold C
    rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  conv_lhs => rw [hD, ← map_mul, htr]
  unfold D
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [Complex.mul_re, pow_two]

private theorem nonneg_sum_squares_le {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i ^ 2) ≤ (∑ i, f i) ^ 2 := by
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hf i)

private theorem nonneg_sum_squares_eq_card {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hEq : (∑ i, f i ^ 2) = (∑ i, f i) ^ 2) :
    Fintype.card {i // f i ≠ 0} ≤ 1 := by
  classical
  let s := ∑ i, f i
  have hle (i : ι) : f i ≤ s := single_le_sum (fun j _ => hf j) (mem_univ i)
  have hgap (i : ι) : 0 ≤ f i * (s - f i) := mul_nonneg (hf i) (sub_nonneg.mpr (hle i))
  have hsum : ∑ i, f i * (s - f i) = 0 := by
    simp only [mul_sub, ← pow_two, sum_sub_distrib, ← sum_mul, hEq]
    change s * s - s ^ 2 = 0
    ring
  have hval (i : ι) (hi : f i ≠ 0) : f i = s := by
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => hgap i)).mp hsum i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi)).symm
  apply Fintype.card_le_one_iff.mpr
  intro ⟨i,hi⟩ ⟨j,hj⟩
  apply Subtype.ext
  by_contra! hn
  have hpair : f i + f j ≤ s := by
    calc
      _ = ∑ k ∈ ({i,j} : Finset ι), f k := by simp [hn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hf k)
  have hs : 0 < s := (lt_of_le_of_ne (hf i) (Ne.symm hi)).trans_le (hle i)
  rw [hval i hi, hval j hj] at hpair
  linarith

/-- The Hilbert–Schmidt square of a PSD block is at most its trace
squared, with equality forcing rank at most one. -/
theorem psd_square_trace_bound {n : ℕ} {H : RegisterMatrix n} (hH : H.PosSemidef) :
    (H * H).trace.re ≤ H.trace.re ^ 2 ∧
      ((H * H).trace.re = H.trace.re ^ 2 → H.rank ≤ 1) := by
  rw [square_trace_re_eq_eigenvalue_square_sum hH.isHermitian,
    trace_re_eq_eigenvalue_sum hH.isHermitian]
  refine ⟨nonneg_sum_squares_le _ hH.eigenvalues_nonneg, ?_⟩
  rw [hH.isHermitian.rank_eq_card_non_zero_eigs]
  exact nonneg_sum_squares_eq_card _ hH.eigenvalues_nonneg

/-- A Hermitian block with one positive eigenvalue and nonnegative trace
has at least its trace squared as Hilbert–Schmidt square. Equality gives
a positive rank-one block. -/
theorem one_positive_square_trace_bound {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian)
    (hpos : positiveCount hH = 1) (ht : 0 ≤ H.trace.re) :
    H.trace.re ^ 2 ≤ (H * H).trace.re ∧
      (H.trace.re ^ 2 = (H * H).trace.re → H.PosSemidef ∧ H.rank = 1) := by
  classical
  let f := hH.eigenvalues
  have hpos' : Fintype.card {i // 0 < f i} = 1 := hpos
  have hne : Nonempty {i // 0 < f i} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨a,ha⟩⟩ := hne
  have hnonpos (i : QubitIndex n) (hi : i ≠ a) : f i ≤ 0 := by
    by_contra! h
    exact hi (congrArg Subtype.val (Fintype.card_le_one_iff.mp hpos'.le ⟨i,h⟩ ⟨a,ha⟩))
  let t := (Finset.univ : Finset (QubitIndex n)).erase a
  have hsum : (∑ i ∈ t, f i) + f a = H.trace.re :=
    (sum_erase_add _ _ (mem_univ a)).trans (trace_re_eq_eigenvalue_sum hH).symm
  have hSq : (∑ i ∈ t, f i ^ 2) + f a ^ 2 = (H * H).trace.re :=
    (sum_erase_add _ _ (mem_univ a)).trans (square_trace_re_eq_eigenvalue_square_sum hH).symm
  have htr : H.trace.re ≤ f a := by
    have hn : (∑ i ∈ t, f i) ≤ 0 :=
      sum_nonpos (fun i hi => hnonpos i (ne_of_mem_erase hi))
    linarith
  have hs : f a ^ 2 ≤ (H * H).trace.re := by
    have hn : 0 ≤ ∑ i ∈ t, f i ^ 2 := sum_nonneg (fun i _ => sq_nonneg (f i))
    linarith
  have hlow : H.trace.re ^ 2 ≤ f a ^ 2 := (sq_le_sq₀ ht ha.le).mpr htr
  refine ⟨hlow.trans hs, fun he => ?_⟩
  have hSumZero : (∑ i ∈ t, f i ^ 2) = 0 := by
    have h := hs.antisymm (he.symm ▸ hlow)
    linarith
  have hOthers (i : QubitIndex n) (hi : i ≠ a) : f i = 0 := by
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hSumZero i
      (mem_erase.mpr ⟨hi,mem_univ i⟩)
    nlinarith [sq_nonneg (f i)]
  have hPSD : H.PosSemidef := hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i => by
    change 0 ≤ f i
    by_cases hi : i = a
    · subst i
      exact ha.le
    · rw [hOthers i hi]
  refine ⟨hPSD, ?_⟩
  rw [hH.rank_eq_card_non_zero_eigs]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    change f i ≠ 0 ↔ 0 < f i
    by_cases hi : i = a
    · subst i
      exact iff_of_true ha.ne' ha
    · rw [hOthers i hi]
      simp)).trans hpos'

end PauliTomography

#print axioms PauliTomography.psd_square_trace_bound
#print axioms PauliTomography.one_positive_square_trace_bound
