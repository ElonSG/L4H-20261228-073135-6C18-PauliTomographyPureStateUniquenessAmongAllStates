import KernelSpectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix Finset Unitary
open scoped Kronecker

namespace PauliTomography

private theorem tensor_sum_sign_not_unique
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∑ i, a i = 0) (hb : ∑ j, b j = 0)
    (hm : 3 ≤ Fintype.card ι) (hn : 2 ≤ Fintype.card κ)
    (i : ι) (j : κ) (hp : 0 < a i + b j)
    (hu : ∀ k : ι × κ, 0 < a k.1 + b k.2 → k = (i,j)) : False := by
  classical
  have hA (k : ι) (hk : k ∈ (univ : Finset ι).erase i) : a k ≤ -b j := by
    have he : (k,j) ≠ (i,j) := fun h => (mem_erase.mp hk).1 (congrArg Prod.fst h)
    have h := not_lt.mp (fun hh => he (hu (k,j) hh))
    linarith
  have hB (k : κ) (hk : k ∈ (univ : Finset κ).erase j) : b k ≤ -a i := by
    have he : (i,k) ≠ (i,j) := fun h => (mem_erase.mp hk).1 (congrArg Prod.snd h)
    have h := not_lt.mp (fun hh => he (hu (i,k) hh))
    linarith
  have hsa := Finset.sum_le_sum hA
  have hsb := Finset.sum_le_sum hB
  rw [Finset.sum_const, nsmul_eq_mul] at hsa hsb
  have haa : (∑ k ∈ (univ : Finset ι).erase i, a k) + a i = 0 := by
    rw [Finset.sum_erase_add _ _ (mem_univ _),ha]
  have hbb : (∑ k ∈ (univ : Finset κ).erase j, b k) + b j = 0 := by
    rw [Finset.sum_erase_add _ _ (mem_univ _),hb]
  have hm' : (2 : ℝ) ≤ ((univ : Finset ι).erase i).card := by
    exact_mod_cast (show 2 ≤ ((univ : Finset ι).erase i).card by
      rw [Finset.card_erase_of_mem (mem_univ _),Finset.card_univ]
      omega)
  have hn' : (1 : ℝ) ≤ ((univ : Finset κ).erase j).card := by
    exact_mod_cast (show 1 ≤ ((univ : Finset κ).erase j).card by
      rw [Finset.card_erase_of_mem (mem_univ _),Finset.card_univ]
      omega)
  have hbi : 0 ≤ b j := by
    by_contra! hneg
    have hai : 0 < a i := by linarith
    have hx := mul_le_mul_of_nonneg_right hn' hai.le
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hm' hbi
  have hai : 0 ≤ a i := by nlinarith
  have hmul' := mul_le_mul_of_nonneg_right hn' hai
  nlinarith

/-- A traceless Kronecker sum with factor dimensions at least three and
two cannot have exactly one positive eigenvalue. -/
theorem positiveCount_kronecker_sum_ne_one
    {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
    (e : ι × κ ≃ η)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAt : A.trace = 0) (hBt : B.trace = 0)
    (hm : 3 ≤ Fintype.card ι) (hn : 2 ≤ Fintype.card κ)
    (hH : (Matrix.reindex e e (A ⊗ₖ (1 : Matrix κ κ ℂ) +
        (1 : Matrix ι ι ℂ) ⊗ₖ B)).IsHermitian) :
    positiveCount hH ≠ 1 := by
  classical
  intro hp
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  have ha : ∑ i, a i = 0 := by
    have ht := congrArg Complex.re (hA.trace_eq_sum_eigenvalues.symm.trans hAt)
    simpa [a,Complex.re_sum] using ht
  have hb : ∑ j, b j = 0 := by
    have ht := congrArg Complex.re (hB.trace_eq_sum_eigenvalues.symm.trans hBt)
    simpa [b,Complex.re_sum] using ht
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix κ κ ℂ := hB.eigenvectorUnitary
  let W := U ⊗ₖ V
  let D := Matrix.diagonal (fun k : ι × κ => ((a k.1 + b k.2 : ℝ) : ℂ))
  let Da := Matrix.diagonal (fun i => (a i : ℂ))
  let Db := Matrix.diagonal (fun j => (b j : ℂ))
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have hV' : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have hAd : A = U * Da * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have hBd : B = V * Db * Vᴴ := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  have hW : Wᴴ * W = 1 := by
    rw [show W = U ⊗ₖ V from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]
  have hD : D = Da ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ Db := by
    unfold D Da Db
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
    simp only [Complex.ofReal_add,mul_one,one_mul]
    exact (Matrix.diagonal_add (fun k : ι × κ => (a k.1 : ℂ)) (fun k => (b k.2 : ℂ))).symm
  have hsplit : A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B = W * D * Wᴴ := by
    rw [hD,show W = U ⊗ₖ V from rfl,Matrix.conjTranspose_kronecker,
      Matrix.mul_add,Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.mul_one,hU',hV',← hAd,← hBd]
  have hpoly :
      (Matrix.reindex e e (A ⊗ₖ (1 : Matrix κ κ ℂ) +
        (1 : Matrix ι ι ℂ) ⊗ₖ B)).charpoly = D.charpoly := by
    rw [Matrix.charpoly_reindex,hsplit,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hW,Matrix.one_mul]
  have hDroots :
      D.charpoly.roots = Multiset.map (fun k : ι × κ => ((a k.1 + b k.2 : ℝ) : ℂ)) univ.val := by
    unfold D
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have hroots := hH.roots_charpoly_eq_eigenvalues
  rw [hpoly,hDroots] at hroots
  let sign (c : ℂ) : Prop := 0 < c.re
  let (c : ℂ) : Decidable (sign c) := inferInstanceAs (Decidable (0 < c.re))
  have hcount := congrArg (fun m : Multiset ℂ => (m.filter sign).card) hroots
  rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map] at hcount
  have hcard : Fintype.card {k : ι × κ // 0 < a k.1 + b k.2} = 1 := by
    rw [Fintype.card_subtype, ← hp]
    unfold positiveCount
    rw [Fintype.card_subtype]
    exact hcount
  obtain ⟨first, he⟩ := Fintype.card_eq_one_iff.mp hcard
  have hu (k : ι × κ) (hk : 0 < a k.1 + b k.2) : k = first.val := by
    exact congrArg Subtype.val (he ⟨k,hk⟩)
  exact tensor_sum_sign_not_unique a b ha hb hm hn first.val.1 first.val.2 first.property hu

end PauliTomography

#print axioms PauliTomography.positiveCount_kronecker_sum_ne_one
