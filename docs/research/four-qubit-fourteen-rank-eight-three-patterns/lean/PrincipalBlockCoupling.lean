import RankEightSpectralPrimitives
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography
namespace FourteenDiamond

private noncomputable def extendByZero {n : ℕ} (e : Fin 2 ↪ QubitIndex n) (x : Fin 2 → ℂ) :
    QubitIndex n → ℂ := Function.extend e x 0

private theorem extendAt {n : ℕ} (e : Fin 2 ↪ QubitIndex n) (x : Fin 2 → ℂ) (i : Fin 2) :
    extendByZero e x (e i) = x i :=
  e.injective.extend_apply x 0 i

private theorem extendAway {n : ℕ} (e : Fin 2 ↪ QubitIndex n) (x : Fin 2 → ℂ) (i : QubitIndex n)
    (hi : i ∉ univ.image e) : extendByZero e x i = 0 := by
  apply Function.extend_apply'
  rintro ⟨j, rfl⟩
  exact hi (mem_image_of_mem _ (mem_univ _))

private theorem mulVec_extend {n : ℕ} (H : RegisterMatrix n) (e : Fin 2 ↪ QubitIndex n)
    (x : Fin 2 → ℂ) (j : QubitIndex n) :
    (H *ᵥ extendByZero e x) j = ∑ i : Fin 2, H j (e i) * x i := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (univ.image e))]
  · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
    exact Finset.sum_congr rfl (fun i _ => by rw [extendAt])
  · intro i _ hi
    rw [extendAway e x i hi, mul_zero]

private theorem quadratic_extend {n : ℕ} (H : RegisterMatrix n) (e : Fin 2 ↪ QubitIndex n)
    (x : Fin 2 → ℂ) :
    star (extendByZero e x) ⬝ᵥ H *ᵥ extendByZero e x =
      star x ⬝ᵥ (H.submatrix e e) *ᵥ x := by
  classical
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (univ.image e))]
  · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
    apply Finset.sum_congr rfl
    intro i _
    change star (extendByZero e x (e i)) * (H *ᵥ extendByZero e x) (e i) =
      star (x i) * ∑ j, H (e i) (e j) * x j
    rw [extendAt, mulVec_extend]
  · intro i _ hi
    change star (extendByZero e x i) * _ = _
    rw [extendAway e x i hi, star_zero, zero_mul]

/-- If a Hermitian matrix has at most one positive eigenvalue, a
positive semidefinite 2×2 principal block cannot couple invertibly to
any two rows. -/
theorem psd_principal_block_coupling_det_zero {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian)
    (hPos : positiveCount hH ≤ 1) (e : Fin 2 ↪ QubitIndex n) (f : Fin 2 → QubitIndex n)
    (hB : (H.submatrix e e).PosSemidef) : (H.submatrix f e).det = 0 := by
  classical
  obtain ⟨P, N, hP, hN, hRank, hEq⟩ := exists_psd_parts_of_block hH
  have hSmall : (P.submatrix e e).rank ≤ 1 :=
    (Matrix.rank_submatrix_le P e e).trans (hRank ▸ hPos)
  have hDet : (P.submatrix e e).det = 0 := by
    by_contra hn
    have h := Matrix.rank_of_det_ne_zero hn
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨x, hx, hPx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  let y := extendByZero e x
  have hPzero : star y ⬝ᵥ P *ᵥ y = 0 := by
    rw [quadratic_extend, hPx, dotProduct_zero]
  have hHnonneg : 0 ≤ star y ⬝ᵥ H *ᵥ y := by
    rw [quadratic_extend]
    exact hB.dotProduct_mulVec_nonneg _
  have hNzero : star y ⬝ᵥ N *ᵥ y = 0 := by
    rw [hEq, Matrix.sub_mulVec, dotProduct_sub, hPzero, zero_sub] at hHnonneg
    exact le_antisymm (neg_nonneg.mp hHnonneg) (hN.dotProduct_mulVec_nonneg y)
  have hHzero : H *ᵥ y = 0 := by
    rw [hEq, Matrix.sub_mulVec, hP.dotProduct_mulVec_zero_iff.mp hPzero,
      hN.dotProduct_mulVec_zero_iff.mp hNzero, sub_self]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x, hx, ?_⟩
  funext i
  have he := congrFun hHzero (f i)
  rw [mulVec_extend] at he
  exact he

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.psd_principal_block_coupling_det_zero
