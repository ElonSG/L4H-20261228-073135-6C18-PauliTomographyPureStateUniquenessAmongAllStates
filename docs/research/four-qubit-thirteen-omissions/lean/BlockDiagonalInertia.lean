import CentralBlockInertia

open Matrix Finset

namespace PauliTomography

private theorem count_reindexed_blockDiagonal
    {ι κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] (e : ι × κ ≃ η)
    (B : κ → Matrix ι ι ℂ) (hB : ∀ i, (B i).IsHermitian)
    (hH : ((Matrix.blockDiagonal B).submatrix e.symm e.symm).IsHermitian)
    (P : ℝ → Prop) [DecidablePred P] :
    Fintype.card {j // P (hH.eigenvalues j)} = ∑ χ, Fintype.card {j // P ((hB χ).eigenvalues j)} := by
  classical
  let H := (Matrix.blockDiagonal B).submatrix e.symm e.symm
  let v (i : ι × κ) : ℝ := (hB i.2).eigenvalues i.1
  let D := Matrix.diagonal (fun i => (v i : ℂ))
  have hp : H.charpoly = D.charpoly := by
    change (Matrix.reindex e e (Matrix.blockDiagonal B)).charpoly = _
    rw [Matrix.charpoly_reindex]
    exact charpoly_eq_of_block_diagonal B hB
  have hDroots : D.charpoly.roots =
      Multiset.map (fun i : ι × κ => (v i : ℂ)) Finset.univ.val := by
    unfold D
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots := hH.roots_charpoly_eq_eigenvalues
  change H.charpoly.roots = _ at hroots
  rw [hp,hDroots] at hroots
  let sign (c : ℂ) : Prop := P c.re
  let (c : ℂ) : Decidable (sign c) := inferInstanceAs (Decidable (P c.re))
  have hcount := congrArg (fun m : Multiset ℂ => (m.filter sign).card) hroots
  rw [Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map] at hcount
  have hs :
      ((Finset.univ : Finset (ι × κ)).val.filter (fun i => P (v i))).card =
        ∑ χ, Fintype.card {j // P ((hB χ).eigenvalues j)} := by
    let f : {i : ι × κ // P (v i)} ≃ (Σ χ : κ, {i : ι // P ((hB χ).eigenvalues i)}) := {
      toFun i := ⟨i.val.2, ⟨i.val.1,i.property⟩⟩
      invFun i := ⟨(i.2.val,i.1),i.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    change (Finset.univ.filter (fun i => P (v i))).card = _
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr f).trans Fintype.card_sigma
  calc
    _ = (Finset.univ.filter (fun i => P (hH.eigenvalues i))).card := Fintype.card_subtype _
    _ = ((Finset.univ : Finset (ι × κ)).val.filter (fun i => P (v i))).card := by
      change (Multiset.filter (fun i => P (hH.eigenvalues i)) Finset.univ.val).card = _
      convert hcount.symm using 2
      all_goals rfl
    _ = _ := hs

/-- Positive inertia is additive over reindexed Hermitian blocks. -/
theorem positiveCount_reindexed_blockDiagonal
    {ι κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] (e : ι × κ ≃ η)
    (B : κ → Matrix ι ι ℂ) (hB : ∀ i, (B i).IsHermitian)
    (hH : ((Matrix.blockDiagonal B).submatrix e.symm e.symm).IsHermitian) :
    positiveCount hH = ∑ χ, positiveCount (hB χ) :=
  count_reindexed_blockDiagonal e B hB hH (fun x => 0 < x)

/-- Negative inertia is additive over reindexed Hermitian blocks. -/
theorem negativeCount_reindexed_blockDiagonal
    {ι κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] (e : ι × κ ≃ η)
    (B : κ → Matrix ι ι ℂ) (hB : ∀ i, (B i).IsHermitian)
    (hH : ((Matrix.blockDiagonal B).submatrix e.symm e.symm).IsHermitian) :
    negativeCount hH = ∑ χ, negativeCount (hB χ) :=
  count_reindexed_blockDiagonal e B hB hH (fun x => x < 0)

theorem rank_reindexed_hermitian_blocks
    {ι κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] (e : ι × κ ≃ η)
    (B : κ → Matrix ι ι ℂ) (hB : ∀ i, (B i).IsHermitian)
    (hH : ((Matrix.blockDiagonal B).submatrix e.symm e.symm).IsHermitian) :
    ((Matrix.blockDiagonal B).submatrix e.symm e.symm).rank = ∑ χ, (B χ).rank := by
  rw [rank_eq_positiveCount_add_negativeCount hH,
    positiveCount_reindexed_blockDiagonal e B hB hH, negativeCount_reindexed_blockDiagonal e B hB hH,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun χ _ => (rank_eq_positiveCount_add_negativeCount (hB χ)).symm)

end PauliTomography

#print axioms PauliTomography.positiveCount_reindexed_blockDiagonal
