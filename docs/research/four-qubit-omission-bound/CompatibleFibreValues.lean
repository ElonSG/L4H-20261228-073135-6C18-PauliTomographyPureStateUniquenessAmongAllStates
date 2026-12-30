import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open Finset

namespace PauliTomography

/-- A complete fibre imposes no missing-frequency condition. -/
def permittedFibreValue {C : Type*} [Fintype C] (F : Finset C) (c : C) : Prop :=
  F = univ ∨ c ∉ F

theorem exists_permitted_fibre_value {C : Type*} [Fintype C] [Nonempty C]
    [DecidableEq C] (F : Finset C) : ∃ c, permittedFibreValue F c := by
  classical
  by_cases h : F = univ
  · exact ⟨Classical.choice inferInstance, Or.inl h⟩
  · have h' : ∃ c : C, c ∉ F := by
      by_contra! hh
      exact h (Finset.eq_univ_of_forall hh)
    obtain ⟨c, hc⟩ := h'
    exact ⟨c, Or.inr hc⟩

/-- With four frequencies, two singleton fibres cannot together forbid
every choice of one affine coordinate. -/
theorem exists_avoiding_two_singletons {C : Type*} [Fintype C] [DecidableEq C]
    [AddGroup C] (hC : Fintype.card C = 4) (a b c : C) :
    ∃ x : C, x ≠ a ∧ x + c ≠ b := by
  classical
  let F : Finset C := {a, b - c}
  have hcard : F.card ≤ 2 := by
    calc
      F.card ≤ ({b - c} : Finset C).card + 1 := Finset.card_insert_le _ _
      _ = _ := by simp
  have hF : F ≠ univ := by
    intro h
    rw [h, card_univ, hC] at hcard
    omega
  obtain ⟨x, hx⟩ : ∃ x : C, x ∉ F := by
    by_contra! hh
    exact hF (Finset.eq_univ_of_forall hh)
  have hxa : x ≠ a := fun h => hx (by simp [F, h])
  have hxb : x ≠ b - c := fun h => hx (by simp [F, h])
  refine ⟨x, hxa, ?_⟩
  intro h
  exact hxb (eq_sub_of_add_eq h)

variable {V C : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C]

/-- A basis with an unrestricted complete fibre lets the value on its sum
with one other basis vector be selected independently. -/
theorem exists_map_for_basis_and_sum
    (B : Module.Basis (Fin 4) (ZMod 2) V) [Nonempty C]
    (F : V → Finset C) (hcomplete : F (B 0) = univ) :
    ∃ z : V →ₗ[ZMod 2] C,
      (∀ i : Fin 4, permittedFibreValue (F (B i)) (z (B i))) ∧
      permittedFibreValue (F (B 0 + B 1)) (z (B 0 + B 1)) := by
  classical
  choose c hc using fun i : Fin 4 => exists_permitted_fibre_value (F (B i))
  obtain ⟨d, hd⟩ := exists_permitted_fibre_value (F (B 0 + B 1))
  let v (i : Fin 4) := if i = 0 then d - c 1 else c i
  let z : V →ₗ[ZMod 2] C := B.constr (ZMod 2) v
  have hz (i : Fin 4) : z (B i) = v i := B.constr_basis _ _ _
  refine ⟨z, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      exact Or.inl hcomplete
    · rw [hz]
      simpa only [v, ite_eq_right hi] using hc i
  · rw [map_add, hz 0, hz 1]
    simpa [v] using hd

/-- Three singleton constraints on the noncentral directions of the
three-colour case admit a missing-frequency selection. -/
theorem exists_map_for_three_singleton_colours
    (B : Module.Basis (Fin 4) (ZMod 2) V) (F : V → Finset C)
    (hC : Fintype.card C = 4) (hcomplete : F (B 0) = univ)
    (b₁ b₂ b₃ b₄ : C)
    (h₁ : F (B 1) = {b₁}) (h₂ : F (B 2) = {b₂})
    (h₃ : F (B 3) = {b₃}) (ε : ZMod 2)
    (h₄ : F (B 1 + B 2 + ε • B 0) = {b₄}) :
    ∃ z : V →ₗ[ZMod 2] C,
      (∀ i : Fin 4, permittedFibreValue (F (B i)) (z (B i))) ∧
      permittedFibreValue (F (B 1 + B 2 + ε • B 0)) (z (B 1 + B 2 + ε • B 0)) := by
  classical
  obtain ⟨c₂, hc₂⟩ := exists_permitted_fibre_value ({b₂} : Finset C)
  obtain ⟨c₃, hc₃⟩ := exists_permitted_fibre_value ({b₃} : Finset C)
  obtain ⟨c₁, hc₁, hc₄⟩ := exists_avoiding_two_singletons hC b₁ b₄ c₂
  let v : Fin 4 → C := ![0, c₁, c₂, c₃]
  let z : V →ₗ[ZMod 2] C := B.constr (ZMod 2) v
  have hz (i : Fin 4) : z (B i) = v i := B.constr_basis _ _ _
  refine ⟨z, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inl hcomplete
    · exact Or.inr (by simpa [v, hz, h₁] using hc₁)
    · simpa [v, hz, h₂] using hc₂
    · simpa [v, hz, h₃] using hc₃
  · exact Or.inr (by simpa [v, h₄, map_smul, hz] using hc₄)

end PauliTomography

#print axioms PauliTomography.exists_map_for_basis_and_sum
#print axioms PauliTomography.exists_map_for_three_singleton_colours
