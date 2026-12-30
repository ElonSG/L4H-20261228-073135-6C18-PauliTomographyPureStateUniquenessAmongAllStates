import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin

open Matrix

namespace PauliTomography

/-- In characteristic two, permutations and their inverses cancel in pairs
in the determinant of a symmetric matrix. A nonzero determinant therefore
has a nonzero term indexed by an involution. -/
theorem exists_involutive_det_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hsymm : ∀ i j, A i j = A j i)
    (hn : A.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, σ⁻¹ = σ ∧ ∀ i, A (σ i) i ≠ 0 := by
  classical
  by_contra h
  apply hn
  rw [Matrix.det_apply]
  let t (σ : Equiv.Perm ι) := Equiv.Perm.sign σ • ∏ i, A (σ i) i
  change ∑ σ, t σ = 0
  have hinv (σ : Equiv.Perm ι) : t σ⁻¹ = t σ := by
    unfold t
    rw [Equiv.Perm.sign_inv]
    congr 1
    refine Fintype.prod_equiv σ.symm _ _ (fun i => ?_)
    change A (σ.symm i) i = A (σ (σ.symm i)) (σ.symm i)
    rw [Equiv.apply_symm_apply, hsymm]
  refine Finset.sum_ninvolution (fun σ : Equiv.Perm ι => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ
    rw [hinv, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro σ ht hin
    apply h
    refine ⟨σ, hin, fun i hz => ?_⟩
    apply ht
    have hp : (∏ j, A (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [t, hp]
  · intro σ
    exact Finset.mem_univ _
  · intro σ
    exact inv_inv σ

/-- An invertible alternating matrix over F₂ has a perfect matching
in the graph of its nonzero entries. -/
theorem exists_matching_of_alternating_det_ne_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hsymm : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0) (hn : A.det ≠ 0) :
    ∃ (k : ℕ) (e : Fin k × Bool ↪ Fin m), m = 2 * k ∧
      ∀ i, A (e (i, true)) (e (i, false)) ≠ 0 := by
  classical
  obtain ⟨σ, hσ, hval⟩ := exists_involutive_det_term A hsymm hn
  have hinv (i : Fin m) : σ (σ i) = i := by
    nth_rw 1 [← hσ]
    exact σ.symm_apply_apply i
  have hne (i : Fin m) : i ≠ σ i := by
    intro heq
    exact hval i (heq ▸ hdiag i)
  let s := Finset.univ.filter fun i : Fin m => i < σ i
  let t := Finset.univ.filter fun i : Fin m => σ i < i
  have hmap : s.map σ.toEmbedding = t := by
    ext i
    rw [Finset.mem_map_equiv]
    rw [show σ.symm i = σ i from DFunLike.congr_fun hσ i]
    simp [s, t, hinv]
  have hdis : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact ((Finset.mem_filter.mp hi).2).not_gt (Finset.mem_filter.mp hj).2
  have hUnion : s ∪ t = Finset.univ := by
    ext i
    simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hne i)
  have hcard : m = 2 * s.card := by
    have hc : t.card = s.card := by rw [← hmap, Finset.card_map]
    have hu := Finset.card_union_of_disjoint hdis
    rw [hUnion, Finset.card_univ, Fintype.card_fin, hc] at hu
    omega
  let a : Fin s.card ≃ s := Fintype.equivOfCardEq (by simp)
  let f (x : Fin s.card × Bool) : Fin m :=
    if x.2 then σ (a x.1).val else (a x.1).val
  have hsmall (i : Fin s.card) : (a i).val < σ (a i).val :=
    (Finset.mem_filter.mp (a i).property).2
  have hlarge (i : Fin s.card) : σ (σ (a i).val) < σ (a i).val := by
    rw [hinv]
    exact hsmall i
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hij
    have hsame : ∀ {i j : Fin s.card}, (a i).val = (a j).val → i = j :=
      fun h => a.injective (Subtype.ext h)
    cases b <;> cases c
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hij
      rw [hsame hij]
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hij
      exact ((hsmall i).not_gt (hij.symm ▸ hlarge j)).elim
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hij
      exact ((hsmall j).not_gt (hij ▸ hlarge i)).elim
    · simp only [f, ↓reduceIte] at hij
      rw [hsame (σ.injective hij)]
  refine ⟨s.card, ⟨f, hf⟩, hcard, fun i => ?_⟩
  change A (σ (a i).val) (a i).val ≠ 0
  exact hval _

/-- The perfect matching in an invertible alternating six-by-six matrix
consists of three disjoint pairs. -/
theorem three_disjoint_pairs_of_alternating_det_ne_zero
    (A : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hsymm : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0) (hn : A.det ≠ 0) :
    ∃ e : Fin 3 × Bool ↪ Fin 6, ∀ i, A (e (i, true)) (e (i, false)) ≠ 0 := by
  obtain ⟨k, e, hk, he⟩ := exists_matching_of_alternating_det_ne_zero A hsymm hdiag hn
  have h : k = 3 := by omega
  subst k
  exact ⟨e, he⟩

end PauliTomography

#print axioms PauliTomography.exists_involutive_det_term
#print axioms PauliTomography.exists_matching_of_alternating_det_ne_zero
#print axioms PauliTomography.three_disjoint_pairs_of_alternating_det_ne_zero
