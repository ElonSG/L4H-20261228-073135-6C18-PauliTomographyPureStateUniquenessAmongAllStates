import FiveActiveTransport
import FourteenRemoveSevenFourRow
open Finset

namespace PauliTomography
namespace FourteenFive

/-- Apply a five-vertex active radius bound when the omission graph has
six singleton components alongside that induced graph. -/
theorem fourteen_rank_eight_uda_of_induced_five {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (D : Set (omittedLabels S))
    (hSix : (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 6)
    (q : Fin 5 ↪ (Dᶜ : Set (omittedLabels S)))
    (edge : Fin 5 → Fin 5 → Prop)
    (hEdges : ∀ i j, ((fourteenOmissionGraph S).induce Dᶜ).Adj (q i) (q j) ↔ edge i j)
    (hNeighbor : ∀ i, ∃ j, edge i j) :
    pauliUDA S := by
  classical
  let R := (fourteenOmissionGraph S).induce Dᶜ
  let C := singletonComponents R
  let d (c : C) : (Dᶜ : Set (omittedLabels S)) := singletonComponentVertex c
  let f (c : C) : PauliLabel 4 := (d c).val.val
  let r : Fin 5 ↪ PauliLabel 4 :=
    q.trans ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))
  have hf : Function.Injective f := fun x y h =>
    singletonComponentVertex_injective (Subtype.ext (Subtype.ext h))
  let _ : Fintype C := Fintype.ofFinite C
  let A := univ.image f
  have hAc : A.card = 6 := by
    change (univ.image f).card = 6
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact hSix
  have hA : A ⊆ omittedLabels S := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
    exact (d c).val.property
  have hQ (i : Fin 5) : r i ∈ omittedLabels S := (q i).val.property
  have hSub : Disjoint A (univ.image r) := by
    apply Finset.disjoint_left.mpr
    intro p ha hr
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hr
    have hEq : q i = d c := Subtype.ext (Subtype.ext he)
    obtain ⟨j, hj⟩ := hNeighbor i
    have hAdjacent : R.Adj (q i) (q j) := (hEdges i j).mpr hj
    rw [hEq] at hAdjacent
    exact singletonComponentVertex_no_adj c (q j) hAdjacent
  have hComm : ∀ p ∈ A, ∀ b ∈ A ∪ univ.image r, commutationPairing p b = 0 := by
    intro p hp b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      exact not_not.mp (singletonComponentVertex_no_adj c (d a))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact not_not.mp (singletonComponentVertex_no_adj c (q i))
  exact fourteen_rank_eight_uda_of_six_and_five hUDP hCard hRank A r hA hQ hAc
    hSub hComm edge hEdges hNeighbor

end FourteenFive
end PauliTomography

#print axioms PauliTomography.FourteenFive.fourteen_rank_eight_uda_of_induced_five
