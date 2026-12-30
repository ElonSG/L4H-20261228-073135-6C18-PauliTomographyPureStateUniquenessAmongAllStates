import CompatibleFibreValues

open Finset

namespace PauliTomography

variable {V C : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C]

/-- The linear map assigns a missing frequency to every incomplete nonzero fibre. -/
def CompatibleFibreSelection (F : V → Finset C) (z : V →ₗ[ZMod 2] C) : Prop :=
  ∀ x ≠ 0, permittedFibreValue (F x) (z x)

/-- Covers the two-neighbour configuration. In a basis consisting of a
complete direction in the isotropic plane, a second direction in that
plane, and the two neighbours, only the basis directions and the sum
of the first two can have nonempty nonzero fibres. -/
theorem compatible_fibre_selection_two_neighbours
    (B : Module.Basis (Fin 4) (ZMod 2) V)
    (F : V → Finset C) (hcomplete : F (B 0) = univ)
    (hcover : ∀ x ≠ 0, (F x).Nonempty →
      (∃ i : Fin 4, x = B i) ∨ x = B 0 + B 1) :
    ∃ z : V →ₗ[ZMod 2] C, CompatibleFibreSelection F z := by
  classical
  let hC : Nonempty C := ⟨0⟩
  obtain ⟨z, hzBasis, hzSum⟩ := exists_map_for_basis_and_sum B F hcomplete
  refine ⟨z, fun x hx => ?_⟩
  by_cases hn : (F x).Nonempty
  · rcases hcover x hx hn with ⟨i, rfl⟩ | rfl
    · exact hzBasis i
    · exact hzSum
  · exact Or.inr fun h => hn ⟨z x, h⟩

/-- In the one-neighbour two-colour configuration, the complete direction,
one representative from each colour, and the unique neighbour form a basis.
The second colour has only one represented direction. -/
theorem compatible_fibre_selection_one_neighbour_two_colours
    (B : Module.Basis (Fin 4) (ZMod 2) V)
    (F : V → Finset C) (hcomplete : F (B 0) = univ)
    (hcover : ∀ x ≠ 0, (F x).Nonempty →
      x = B 0 ∨ x = B 1 ∨ x = B 0 + B 1 ∨ x = B 2 ∨ x = B 3) :
    ∃ z : V →ₗ[ZMod 2] C, CompatibleFibreSelection F z := by
  apply compatible_fibre_selection_two_neighbours B F hcomplete
  intro x hx hF
  rcases hcover x hx hF with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩

/-- In the one-neighbour three-colour configuration, the third singleton
colour direction is the sum of the other colour representatives, with
an optional addition of the complete direction. -/
theorem compatible_fibre_selection_one_neighbour_three_colours
    (B : Module.Basis (Fin 4) (ZMod 2) V)
    (F : V → Finset C) (hC : Fintype.card C = 4) (hcomplete : F (B 0) = univ)
    (b₁ b₂ b₃ b₄ : C)
    (h₁ : F (B 1) = {b₁}) (h₂ : F (B 2) = {b₂})
    (h₃ : F (B 3) = {b₃}) (ε : ZMod 2)
    (h₄ : F (B 1 + B 2 + ε • B 0) = {b₄})
    (hcover : ∀ x ≠ 0, (F x).Nonempty →
      (∃ i : Fin 4, x = B i) ∨ x = B 1 + B 2 + ε • B 0) :
    ∃ z : V →ₗ[ZMod 2] C, CompatibleFibreSelection F z := by
  classical
  obtain ⟨z, hzBasis, hzSum⟩ := exists_map_for_three_singleton_colours B F hC hcomplete
    b₁ b₂ b₃ b₄ h₁ h₂ h₃ ε h₄
  refine ⟨z, fun x hx => ?_⟩
  by_cases hn : (F x).Nonempty
  · rcases hcover x hx hn with ⟨i, rfl⟩ | rfl
    · exact hzBasis i
    · exact hzSum
  · exact Or.inr fun h => hn ⟨z x, h⟩

end PauliTomography

#print axioms PauliTomography.compatible_fibre_selection_two_neighbours
#print axioms PauliTomography.compatible_fibre_selection_one_neighbour_two_colours
#print axioms PauliTomography.compatible_fibre_selection_one_neighbour_three_colours
