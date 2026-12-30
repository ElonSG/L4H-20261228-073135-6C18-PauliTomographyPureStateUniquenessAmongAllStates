import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Sum

open Matrix Unitary
open scoped ComplexOrder

namespace PauliTomography

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of strictly positive eigenvalues, counted with multiplicity. -/
noncomputable def positiveCount {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℕ :=
  Fintype.card {i // 0 < hH.eigenvalues i}

/-- Number of strictly negative eigenvalues, counted with multiplicity. -/
noncomputable def negativeCount {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℕ :=
  Fintype.card {i // hH.eigenvalues i < 0}

theorem rank_eq_positiveCount_add_negativeCount {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : H.rank = positiveCount hH + negativeCount hH := by
  classical
  rw [hH.rank_eq_card_non_zero_eigs]
  let p (i : ι) := 0 < hH.eigenvalues i
  let q (i : ι) := hH.eigenvalues i < 0
  have he : {i // hH.eigenvalues i ≠ 0} ≃ {i // p i ∨ q i} :=
    Equiv.subtypeEquivRight fun i =>
      ⟨fun hi => (lt_or_gt_of_ne hi).symm, fun hi => hi.elim ne_of_gt ne_of_lt⟩
  have hd : Disjoint p q := by
    intro r hrp hrq i hi
    exact (hrp i hi).not_gt (hrq i hi)
  exact (Fintype.card_congr he).trans (Fintype.card_subtype_or_disjoint _ _ hd)

private theorem rank_conjugate (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ (Matrix ι ι ℂ) U A).rank = A.rank := by
  rw [conjStarAlgAut_apply, ← coe_star]
  simp [-isUnit_iff_ne_zero, -coe_star]

private theorem trace_conjugate (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ (Matrix ι ι ℂ) U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem posSemidef_conjugate (U : unitary (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : (conjStarAlgAut ℂ (Matrix ι ι ℂ) U A).PosSemidef := by
  rw [conjStarAlgAut_apply, (isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff]
  exact hA

private theorem rank_ge_card_pos_of_sub_eq_diagonal (A B : Matrix ι ι ℂ) (vals : ι → ℝ)
    (hB : B.PosSemidef) (hAB : A - B = diagonal (fun i => (vals i : ℂ))) :
    Fintype.card {i // 0 < vals i} ≤ A.rank := by
  let I := {i // 0 < vals i}
  let e : I → ι := Subtype.val
  have hprincipal := congrArg (fun M : Matrix ι ι ℂ => M.submatrix e e) hAB
  rw [submatrix_sub, submatrix_diagonal _ _ Subtype.val_injective] at hprincipal
  have hdiag : (diagonal (fun i : I => (vals (e i) : ℂ))).PosDef :=
    PosDef.diagonal fun i => by exact_mod_cast i.property
  have hpos : (A.submatrix e e).PosDef := by
    rw [sub_eq_iff_eq_add.mp hprincipal]
    exact hdiag.add_posSemidef (hB.submatrix e)
  have hrank := rank_of_det_ne_zero hpos.det_pos.ne'
  exact hrank.symm.trans_le (rank_submatrix_le A e e)

/-- Each inertia count of a difference of positive semidefinite matrices is
bounded by the rank of the corresponding term. -/
theorem inertia_le_ranks_of_sub {A B : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    positiveCount (hA.isHermitian.sub hB.isHermitian) ≤ A.rank ∧
    negativeCount (hA.isHermitian.sub hB.isHermitian) ≤ B.rank := by
  let hH : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  let U := star hH.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hdiag : C A - C B = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    rw [← map_sub]
    exact hH.conjStarAlgAut_star_eigenvectorUnitary
  have hdiagNeg : C B - C A = diagonal (fun i => ((-hH.eigenvalues i : ℝ) : ℂ)) := by
    rw [← neg_sub, hdiag, diagonal_neg]
    congr 1
    funext i
    simp
  have hp := rank_ge_card_pos_of_sub_eq_diagonal (C A) (C B) hH.eigenvalues
    (posSemidef_conjugate U hB) hdiag
  have hn := rank_ge_card_pos_of_sub_eq_diagonal (C B) (C A) (fun i => -hH.eigenvalues i)
    (posSemidef_conjugate U hA) hdiagNeg
  change positiveCount hH ≤ A.rank ∧ negativeCount hH ≤ B.rank
  refine ⟨hp.trans_eq (rank_conjugate U A), ?_⟩
  unfold negativeCount
  let e : {i // hH.eigenvalues i < 0} ≃ {i // 0 < -hH.eigenvalues i} :=
    Equiv.subtypeEquivRight fun _ => neg_pos.symm
  exact (Fintype.card_congr e).trans_le (hn.trans_eq (rank_conjugate U B))

private noncomputable def spectralForm (U : unitary (Matrix ι ι ℂ)) (f : ι → ℝ) :
    Matrix ι ι ℂ :=
  conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal fun i => (f i : ℂ))

private theorem spectralForm_psd (U : unitary (Matrix ι ι ℂ)) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (spectralForm U f).PosSemidef :=
  posSemidef_conjugate U (PosSemidef.diagonal fun i => (show 0 ≤ (f i : ℂ) from Complex.zero_le_real.mpr (hf i)))

private theorem spectralForm_trace (U : unitary (Matrix ι ι ℂ)) (f : ι → ℝ) :
    (spectralForm U f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  unfold spectralForm
  rw [trace_conjugate, trace_diagonal, Complex.ofReal_sum]

private theorem spectralForm_rank (U : unitary (Matrix ι ι ℂ)) (f : ι → ℝ) :
    (spectralForm U f).rank = Fintype.card {i // f i ≠ 0} := by
  classical
  unfold spectralForm
  rw [rank_conjugate, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

private theorem positive_negative_parts {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hzero : H.trace = 0) (hne : H ≠ 0) :
    let p := fun i => max (hH.eigenvalues i) 0
    let q := fun i => max (-hH.eigenvalues i) 0
    (∀ i, p i - q i = hH.eigenvalues i) ∧
      (∑ i, p i) = (∑ i, q i) ∧ 0 < (∑ i, p i) := by
  classical
  dsimp
  let p (i : ι) := max (hH.eigenvalues i) 0
  let q (i : ι) := max (-hH.eigenvalues i) 0
  have hsplit (i : ι) : p i - q i = hH.eigenvalues i := by
    rcases le_or_gt 0 (hH.eigenvalues i) with hi | hi
    · simp [p, q, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · simp [p, q, max_eq_right hi.le, max_eq_left (neg_nonneg.mpr hi.le)]
  have hsum : (∑ i, hH.eigenvalues i) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    have heq : H.trace = ∑ i, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    exact heq.symm.trans hzero
  have hmatch : (∑ i, p i) = (∑ i, q i) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [hsplit] using hsum
  have hp (i : ι) : 0 ≤ p i := le_max_right _ _
  have hq (i : ι) : 0 ≤ q i := le_max_right _ _
  refine ⟨hsplit, hmatch, lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) ?_⟩
  intro hs
  have hq₀ : (∑ i, q i) = 0 := hmatch.symm.trans hs.symm
  have hip := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hs.symm
  have hiq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp hq₀
  apply hne
  apply hH.eigenvalues_eq_zero_iff.mp
  funext i
  rw [← hsplit i, hip i (Finset.mem_univ i), hiq i (Finset.mem_univ i), sub_zero]
  rfl

/-- A nonzero traceless Hermitian matrix has eigenvalues of both signs. -/
theorem positive_negative_counts_pos {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hzero : H.trace = 0) (hne : H ≠ 0) : 0 < positiveCount hH ∧ 0 < negativeCount hH := by
  classical
  obtain ⟨_, hmatch, ht⟩ := positive_negative_parts hH hzero hne
  dsimp at hmatch ht
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp ht
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp
    (hmatch ▸ ht)
  exact ⟨Fintype.card_pos_iff.mpr ⟨⟨i, by simpa using hi⟩⟩,
    Fintype.card_pos_iff.mpr ⟨⟨j, by simpa using hj⟩⟩⟩

/-- Normalize the two spectral parts of a nonzero traceless Hermitian matrix
to unit-trace positive semidefinite matrices, retaining each inertia count. -/
theorem exists_normalized_spectral_parts {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hzero : H.trace = 0) (hne : H ≠ 0) :
    ∃ P N : Matrix ι ι ℂ, ∃ t : ℝ, 0 < t ∧
      P.PosSemidef ∧ N.PosSemidef ∧ P.trace = 1 ∧ N.trace = 1 ∧
      P.rank = positiveCount hH ∧ N.rank = negativeCount hH ∧
      H = (t : ℂ) • (P - N) := by
  classical
  let p (i : ι) := max (hH.eigenvalues i) 0
  let q (i : ι) := max (-hH.eigenvalues i) 0
  let t := ∑ i, p i
  obtain ⟨hsplit, hmatch, ht⟩ := positive_negative_parts hH hzero hne
  change 0 < t at ht
  change t = ∑ i, q i at hmatch
  let U := hH.eigenvectorUnitary
  let P := spectralForm U (fun i => p i / t)
  let N := spectralForm U (fun i => q i / t)
  have hP : P.PosSemidef := spectralForm_psd _ _ fun i =>
    div_nonneg (le_max_right _ _) ht.le
  have hN : N.PosSemidef := spectralForm_psd _ _ fun i =>
    div_nonneg (le_max_right _ _) ht.le
  have hPtr : P.trace = 1 := by
    rw [spectralForm_trace, ← Finset.sum_div]
    change ((t / t : ℝ) : ℂ) = 1
    simp [ht.ne']
  have hNtr : N.trace = 1 := by
    rw [spectralForm_trace, ← Finset.sum_div, ← hmatch]
    simp [ht.ne']
  have hPr : P.rank = positiveCount hH := by
    rw [spectralForm_rank]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      by_cases hi : 0 < hH.eigenvalues i
      · simp [p, max_eq_left hi.le, div_ne_zero hi.ne' ht.ne', hi]
      · simp [p, max_eq_right (le_of_not_gt hi), hi])
  have hNr : N.rank = negativeCount hH := by
    rw [spectralForm_rank]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      by_cases hi : hH.eigenvalues i < 0
      · have hi' := neg_pos.mpr hi
        simp [q, max_eq_left hi'.le, div_ne_zero hi'.ne' ht.ne', hi]
      · simp [q, max_eq_right (neg_nonpos.mpr (le_of_not_gt hi)), hi])
  refine ⟨P, N, t, ht, hP, hN, hPtr, hNtr, hPr, hNr, ?_⟩
  conv_lhs => rw [hH.spectral_theorem]
  simp only [P, N, spectralForm, ← map_sub, ← map_smul]
  congr 1
  rw [diagonal_sub, ← diagonal_smul]
  congr 1
  funext i
  change (hH.eigenvalues i : ℂ) =
    (t : ℂ) * ((p i / t : ℝ) - (q i / t : ℝ))
  exact_mod_cast (show hH.eigenvalues i = t * (p i / t - q i / t) by
    rw [← sub_div, mul_div_cancel₀ (p i - q i) ht.ne']
    exact (hsplit i).symm)

end PauliTomography

#print axioms PauliTomography.rank_eq_positiveCount_add_negativeCount
#print axioms PauliTomography.inertia_le_ranks_of_sub
#print axioms PauliTomography.positive_negative_counts_pos
#print axioms PauliTomography.exists_normalized_spectral_parts
