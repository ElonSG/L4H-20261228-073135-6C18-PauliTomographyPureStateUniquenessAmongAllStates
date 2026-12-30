import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Finset Module
open LinearMap (BilinForm)

namespace PauliTomography

/-- The dimension of a span controls the number of independent
nondegenerate pairs orthogonal to it. If the span is itself
isotropic, its vectors are independent of all those pairs. -/
theorem orthogonal_matching_dimension {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : BilinForm K V) (hB : B.Nondegenerate)
    (hSym : B.IsSymm) (hAlt : ∀ x, B x x = 0)
    (W : Submodule K V) (m : ℕ) (f : Fin m × Bool → V)
    (hf : ∀ i, f i ∈ B.orthogonal W)
    (hEdge : ∀ i, B (f (i,false)) (f (i,true)) ≠ 0)
    (hCross : ∀ i j : Fin m, i ≠ j → ∀ a b, B (f (i,a)) (f (j,b)) = 0) :
    finrank K W + 2*m ≤ finrank K V ∧
      (W ≤ B.orthogonal W → 2*(finrank K W+m) ≤ finrank K V) := by
  classical
  let other (i : Fin m × Bool) : Fin m × Bool := (i.1,!i.2)
  have hOther (i : Fin m × Bool) : B (f i) (f (other i)) ≠ 0 := by
    rcases i with ⟨i,b⟩
    cases b
    · exact hEdge i
    · exact fun h => hEdge i (hSym.eq_iff.mp h)
  have hVan (i j : Fin m × Bool) (hij : j ≠ i) : B (f j) (f (other i)) = 0 := by
    by_cases h : j.1 = i.1
    · have h' : j = other i := by
        rcases i with ⟨i,a⟩
        rcases j with ⟨j,b⟩
        dsimp at h
        subst j
        cases a <;> cases b <;> simp_all [other]
      rw [h']
      exact hAlt _
    · exact hCross j.1 i.1 h j.2 (!i.2)
  have hSum (g : Fin m × Bool → K)
      (h : (∑ i, g i • f i) ∈ W) (i : Fin m × Bool) : g i = 0 := by
    have hz : B (∑ j, g j • f j) (f (other i)) = 0 := hf (other i) _ h
    rw [BilinForm.sum_left] at hz
    simp_rw [BilinForm.smul_left] at hz
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hVan i j hj,mul_zero]) (by simp)] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hOther i)
  have hInd : LinearIndependent K f :=
    Fintype.linearIndependent_iff.mpr (fun g hg i => hSum g (hg.symm ▸ W.zero_mem) i)
  let U := Submodule.span K (Set.range f)
  have hU : U ≤ B.orthogonal W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)
  have hInf : W ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx.2
    have he (i : Fin m × Bool) := hSum g (hg.symm ▸ hx.1) i
    simpa only [he,zero_smul,Finset.sum_const_zero] using hg.symm
  have hu : finrank K U = m*2 := by
    rw [finrank_span_eq_card hInd,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have hO := B.finrank_orthogonal hB W
  have hW := Submodule.finrank_le W
  constructor
  · have hDim := Submodule.finrank_mono hU
    rw [hu,hO] at hDim
    omega
  · intro hIso
    have hSup := Submodule.finrank_mono (sup_le hIso hU)
    have hRank := Submodule.finrank_sup_add_finrank_inf_eq W U
    rw [hInf,finrank_bot,add_zero,hu] at hRank
    rw [hRank,hO] at hSup
    omega

end PauliTomography

#print axioms PauliTomography.orthogonal_matching_dimension
