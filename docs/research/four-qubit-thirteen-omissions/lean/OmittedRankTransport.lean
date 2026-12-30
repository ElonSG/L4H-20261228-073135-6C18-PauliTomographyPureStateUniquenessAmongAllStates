import RankSixPhysicalAlignment

open Matrix Finset

namespace PauliTomography

private noncomputable def omittedImageEquiv {n : ℕ} (e : PauliLabel n ≃ PauliLabel n)
    (S : Set (PauliLabel n)) : omittedLabels S ≃ omittedLabels (e '' S) where
  toFun p := ⟨e p.val, mem_omittedLabels.mpr (by
    rintro ⟨q,hq,heq⟩
    exact (mem_omittedLabels.mp p.property) (e.injective heq ▸ hq))⟩
  invFun p := ⟨e.symm p.val, mem_omittedLabels.mpr (fun h =>
    (mem_omittedLabels.mp p.property) ⟨e.symm p.val,h,e.apply_symm_apply _⟩)⟩
  left_inv p := Subtype.ext (e.symm_apply_apply p.val)
  right_inv p := Subtype.ext (e.apply_symm_apply p.val)

theorem omitted_rank_image_eq {n : ℕ} (e : PauliLabel n ≃ PauliLabel n)
    (S : Set (PauliLabel n))
    (he : ∀ p q, commutationPairing (e p) (e q) = commutationPairing p q) :
    (omittedCommutationMatrix (e '' S)).rank = (omittedCommutationMatrix S).rank := by
  let f := omittedImageEquiv e S
  have h : (omittedCommutationMatrix (e '' S)).submatrix f f = omittedCommutationMatrix S := by
    ext i j
    exact he i.val j.val
  rw [← h]
  exact (Matrix.rank_submatrix _ f f).symm

theorem omitted_card_image_eq {n : ℕ} (e : PauliLabel n ≃ PauliLabel n)
    (S : Set (PauliLabel n)) : (omittedLabels (e '' S)).card = (omittedLabels S).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (omittedImageEquiv e S)).symm

theorem no_four_pairs_image {n : ℕ} (e : PauliLabel n ≃ PauliLabel n) (S : Set (PauliLabel n))
    (he : ∀ p q, commutationPairing (e p) (e q) = commutationPairing p q)
    (hNo : ¬ ∃ f : Fin 4 × Bool ↪ PauliLabel n, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ¬ ∃ f : Fin 4 × Bool ↪ PauliLabel n, (∀ u, f u ∉ e '' S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  rintro ⟨f,hf,hp⟩
  apply hNo
  refine ⟨f.trans e.symm.toEmbedding, ?_, ?_⟩
  · intro u hu
    exact hf u ⟨e.symm (f u),hu,e.apply_symm_apply _⟩
  · intro i
    rw [← he]
    change commutationPairing (e (e.symm (f (i,false)))) (e (e.symm (f (i,true)))) ≠ 0
    simpa only [e.apply_symm_apply] using hp i

end PauliTomography

#print axioms PauliTomography.omitted_rank_image_eq
