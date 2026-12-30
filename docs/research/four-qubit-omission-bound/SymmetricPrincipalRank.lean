import AlternatingMatching
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Field.ZMod

open Matrix

namespace PauliTomography

/-- An independent spanning set of columns of a symmetric matrix indexes
a nonsingular principal submatrix of order equal to the matrix rank. -/
theorem exists_nonsingular_principal_of_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hsymm : ∀ i j, A i j = A j i) :
    ∃ e : Fin A.rank ↪ ι, (A.submatrix e e).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) A.col
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hk : Fintype.card κ = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let h := Fintype.equivOfCardEq (hk.trans (Fintype.card_fin A.rank).symm)
  let e : Fin A.rank ↪ ι := h.symm.toEmbedding.trans ⟨a, ha⟩
  have hrange : Set.range (A.col ∘ e) = Set.range (A.col ∘ a) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨h.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨h i, by simp [e, Function.comp_def]⟩
  have hspan' : Submodule.span (ZMod 2) (Set.range (A.col ∘ e)) =
      Submodule.span (ZMod 2) (Set.range A.col) := hrange ▸ hspan
  have hli' : LinearIndependent (ZMod 2) (A.col ∘ e) := hli.comp h.symm h.symm.injective
  refine ⟨e, ?_⟩
  intro hz
  obtain ⟨v, hv, hzero⟩ := exists_mulVec_eq_zero_iff.mpr hz
  have hzero' (i : Fin A.rank) : ∑ j, v j * A (e j) (e i) = 0 := by
    have hi := congrFun hzero i
    change (∑ j, A (e i) (e j) * v j) = 0 at hi
    simpa only [hsymm (e i), mul_comm (v _)] using hi
  let L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := { 
    toFun x := ∑ j, v j * x (e j)
    map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' c x := by simp [mul_left_comm, ← Finset.mul_sum] }
  have hle : Submodule.span (ZMod 2) (Set.range (A.col ∘ e)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hzero' i
  have hB (i : ι) : L (A.col i) = 0 := by
    apply hle
    rw [hspan']
    exact Submodule.subset_span (Set.mem_range_self i)
  have hs : (∑ j, v j • (A.col ∘ e) j) = 0 := by
    ext i
    have hb := hB i
    change (∑ j, v j * A (e j) i) = 0 at hb
    rw [Finset.sum_apply]
    change (∑ j, v j * A i (e j)) = 0
    simpa only [hsymm (e _)] using hb
  apply hv
  funext i
  exact (Fintype.linearIndependent_iff.mp hli') v hs i

end PauliTomography

#print axioms PauliTomography.exists_nonsingular_principal_of_rank
