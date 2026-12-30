import SingleActiveInertia

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

theorem singleActive_embed_rank (B : CentralThree → RegisterMatrix 1)
    (hB : ∀ χ, (B χ).IsHermitian) :
    (singleActiveAssemble B).rank = ∑ χ, (B χ).rank := by
  classical
  have hH : (singleActiveAssemble B).IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    change (Matrix.blockDiagonal B)ᴴ = Matrix.blockDiagonal B
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun i => (hB i).eq)
  let H := singleActiveAssemble B
  let v (i : QubitIndex 1 × CentralThree) : ℝ := (hB i.2).eigenvalues i.1
  let D := Matrix.diagonal (fun i => (v i : ℂ))
  have hp : H.charpoly = D.charpoly := by
    change (Matrix.reindex singleActiveIndexEquiv singleActiveIndexEquiv (Matrix.blockDiagonal B)).charpoly = _
    rw [Matrix.charpoly_reindex]
    exact charpoly_eq_of_block_diagonal B hB
  have hDroots : D.charpoly.roots =
      Multiset.map (fun i : QubitIndex 1 × CentralThree => (v i : ℂ)) Finset.univ.val := by
    unfold D
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots := hH.roots_charpoly_eq_eigenvalues
  change H.charpoly.roots = _ at hroots
  rw [hp,hDroots] at hroots
  let nz (c : ℂ) : Prop := c ≠ 0
  let (c : ℂ) : Decidable (nz c) := inferInstanceAs (Decidable (c ≠ 0))
  have hcount := congrArg (fun m : Multiset ℂ => (m.filter nz).card) hroots
  rw [Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map] at hcount
  have hfilter {ι : Type} (f : ι → ℝ) [Fintype ι] :
      (Multiset.filter (fun x => f x ≠ 0) Finset.univ.val).card =
        (Multiset.filter (fun x => (f x : ℂ) ≠ 0) Finset.univ.val).card := by
    congr 1
    apply Multiset.filter_congr
    intro x _
    exact (not_congr Complex.ofReal_eq_zero).symm
  have hs :
      ((Finset.univ : Finset (QubitIndex 1 × CentralThree)).val.filter (fun i => v i ≠ 0)).card =
        ∑ χ, (B χ).rank := by
    let e : {i : QubitIndex 1 × CentralThree // v i ≠ 0} ≃
        (Σ χ : CentralThree, {i : QubitIndex 1 // (hB χ).eigenvalues i ≠ 0}) := {
      toFun i := ⟨i.val.2, ⟨i.val.1,i.property⟩⟩
      invFun i := ⟨(i.2.val,i.1),i.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    change (Finset.univ.filter (fun i => v i ≠ 0)).card = _
    rw [← Fintype.card_subtype]
    simp_rw [fun χ => (hB χ).rank_eq_card_non_zero_eigs]
    exact (Fintype.card_congr e).trans Fintype.card_sigma
  rw [hH.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  change (Multiset.filter (fun i => hH.eigenvalues i ≠ 0) Finset.univ.val).card = _
  exact (hfilter hH.eigenvalues).trans (hcount.symm.trans ((hfilter v).symm.trans hs))

theorem singleActive_assemble_hermitian (B : CentralThree → RegisterMatrix 1)
    (hB : ∀ χ, (B χ).IsHermitian) : (singleActiveAssemble B).IsHermitian := by
  apply Matrix.IsHermitian.submatrix
  change (Matrix.blockDiagonal B)ᴴ = Matrix.blockDiagonal B
  rw [Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun i => (hB i).eq)

theorem singleActive_pair_rank_trace (χ : CentralThree) (hχ : χ ≠ 0)
    (P Q : RegisterMatrix 1) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hp : P.rank = 1) (hq : Q.rank = 1) (ht : P.trace = Q.trace) :
    let B := fun ψ : CentralThree => if ψ = 0 then P else if ψ = χ then -Q else 0
    (singleActiveAssemble B).IsHermitian ∧ (singleActiveAssemble B).trace = 0 ∧
      (singleActiveAssemble B).rank = 2 := by
  classical
  let B := fun ψ : CentralThree => if ψ = 0 then P else if ψ = χ then -Q else 0
  have hB (ψ : CentralThree) : (B ψ).IsHermitian := by
    unfold B
    split
    · exact hP
    · split
      · exact hQ.neg
      · exact (Matrix.PosSemidef.zero : (0 : RegisterMatrix 1).PosSemidef).isHermitian
  have hf {M : Type} [AddCommMonoid M] (f : RegisterMatrix 1 → M) (hzero : f 0 = 0) :
      (∑ ψ, f (B ψ)) = f P + f (-Q) := by
    have h (ψ : CentralThree) :
        f (B ψ) = (if ψ = 0 then f P else 0) + (if ψ = χ then f (-Q) else 0) := by
      by_cases hψ : ψ = 0
      · subst ψ
        simp [B,Ne.symm hχ]
      · by_cases hψ' : ψ = χ <;> simp [B,hψ,hψ',hzero,hχ]
    simp_rw [h,Finset.sum_add_distrib]
    simp
  change (singleActiveAssemble B).IsHermitian ∧ (singleActiveAssemble B).trace = 0 ∧
    (singleActiveAssemble B).rank = 2
  refine ⟨singleActive_assemble_hermitian B hB, ?_, ?_⟩
  · rw [singleActive_trace, hf Matrix.trace (Matrix.trace_zero _ _), Matrix.trace_neg, ht, add_neg_cancel]
  · have hN : (-Q).rank = Q.rank := by
      have he : -Q = (-1 : RegisterMatrix 1) * Q := by rw [neg_mul, Matrix.one_mul]
      have hUnit : IsUnit (-1 : RegisterMatrix 1) := isUnit_one.neg
      rw [he, Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)]
    rw [singleActive_embed_rank B hB, hf Matrix.rank Matrix.rank_zero, hN, hp,hq]

end PauliTomography

#print axioms PauliTomography.singleActive_embed_rank
#print axioms PauliTomography.singleActive_pair_rank_trace
