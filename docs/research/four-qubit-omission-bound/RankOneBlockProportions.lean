import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Sum

open Matrix
open scoped ComplexOrder

namespace PauliTomography

/-- A diagonal entry of a positive semidefinite matrix is nonnegative. -/
private theorem psd_diagonal_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : 0 ≤ A i i := by
  simpa [Matrix.mulVec_single, Pi.single_apply] using hA.dotProduct_mulVec_nonneg (Pi.single i 1)

/-- A zero diagonal entry of a positive semidefinite matrix forces the
whole corresponding column to vanish. -/
private theorem zero_column_of_psd_diagonal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) (hi : A i i = 0) :
    ∀ j, A j i = 0 := by
  have hq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℂ)) = 0 := by
    simpa [Matrix.mulVec_single, Pi.single_apply] using hi
  have hv := hA.dotProduct_mulVec_zero_iff.mp hq
  intro j
  simpa [Matrix.mulVec_single] using congrFun hv j

/-- When positive block summands add to a nonzero positive semidefinite matrix
of rank one, they are all nonnegative multiples of that matrix. -/
theorem exists_weights_of_psd_sum_rank_one
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : κ → Matrix ι ι ℂ) (hA : ∀ i, (A i).PosSemidef)
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP₁ : P.rank = 1)
    (hsum : ∑ i, A i = P) :
    ∃ t : κ → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      ∀ i, A i = (t i : ℂ) • P := by
  classical
  let hH := hP.isHermitian
  let vals := hH.eigenvalues
  let U := star hH.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  let B (i : κ) := C (A i)
  have hdiag : C P = diagonal (fun j => (vals j : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have hB (i : κ) : (B i).PosSemidef := by
    unfold B C
    rw [Unitary.conjStarAlgAut_apply,
      (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff]
    exact hA i
  have hsumB : ∑ i, B i = diagonal (fun j => (vals j : ℂ)) := by
    change ∑ i, C (A i) = _
    rw [← map_sum, hsum, hdiag]
  have hcount : Fintype.card {j // vals j ≠ 0} = 1 :=
    hH.rank_eq_card_non_zero_eigs.symm.trans hP₁
  have hne : Nonempty {j // vals j ≠ 0} := Fintype.card_pos_iff.mp (by rw [hcount]; omega)
  obtain ⟨j₀,hj₀⟩ := hne
  have hpos : 0 < vals j₀ := lt_of_le_of_ne (hP.eigenvalues_nonneg j₀) hj₀.symm
  have hzero (j : ι) (hj : j ≠ j₀) : vals j = 0 := by
    by_contra hnj
    have htwo : 1 < Fintype.card {j // vals j ≠ 0} :=
      Fintype.one_lt_card_iff.mpr ⟨⟨j,hnj⟩,⟨j₀,hj₀⟩,fun h => hj (congrArg Subtype.val h)⟩
    omega
  have hreal (i : κ) (j : ι) : ((B i j j).re : ℂ) = B i j j := by
    have hj := Complex.le_def.mp (psd_diagonal_nonnegative (hB i) j)
    apply Complex.ext
    · simp
    · exact (Complex.ofReal_im _).trans hj.2
  have hNonneg (i : κ) (j : ι) : 0 ≤ (B i j j).re :=
    (Complex.le_def.mp (psd_diagonal_nonnegative (hB i) j)).1
  have hdiagSum (j : ι) : ∑ i, (B i j j).re = vals j := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hsumB
    change ((∑ i, B i) j j).re = _ at h
    rw [Matrix.sum_apply, Complex.re_sum, diagonal_apply_eq, Complex.ofReal_re] at h
    exact h
  have hdiagZero (i : κ) (j : ι) (hj : j ≠ j₀) : B i j j = 0 := by
    have hs : (∑ i, (B i j j).re) = 0 := (hdiagSum j).trans (hzero j hj)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hNonneg i j)).mp hs i
      (Finset.mem_univ i)
    rw [← hreal, hi, Complex.ofReal_zero]
  let t (i : κ) := (B i j₀ j₀).re / vals j₀
  have ht (i : κ) : 0 ≤ t i := div_nonneg (hNonneg i j₀) hpos.le
  have ht₁ : (∑ i, t i) = 1 := by
    dsimp [t]
    rw [← Finset.sum_div, hdiagSum, div_self hpos.ne']
  refine ⟨t, ht, ht₁, fun i => ?_⟩
  apply C.injective
  change C (A i) = C ((t i : ℂ) • P)
  rw [map_smul, hdiag]
  change B i = _
  ext x y
  by_cases hy : y = j₀
  · subst y
    by_cases hx : x = j₀
    · subst x
      rw [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne', hreal]
    · have hb := zero_column_of_psd_diagonal_zero (hB i) x (hdiagZero i x hx) j₀
      have hc : B i x j₀ = 0 := by
        have hsym := (hB i).isHermitian.apply j₀ x
        rw [hb] at hsym
        exact star_eq_zero.mp hsym
      simp [hc, hx]
  · have hb := zero_column_of_psd_diagonal_zero (hB i) y (hdiagZero i y hy) x
    by_cases hx : x = y <;> simp [hb, hx, hzero y hy, hdiagZero i y hy]

end PauliTomography

#print axioms PauliTomography.exists_weights_of_psd_sum_rank_one
