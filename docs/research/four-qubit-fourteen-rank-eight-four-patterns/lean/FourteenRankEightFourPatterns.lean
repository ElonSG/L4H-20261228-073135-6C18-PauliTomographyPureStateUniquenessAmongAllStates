import FourteenRankEightCommutingClass

open Finset

namespace PauliTomography
namespace BasisCube

/-- Ten singleton components of any induced remainder would give ten
pairwise commuting omissions and exclude UDP/UDA separation. -/
theorem four_qubit_rank_eight_fourteen_not_ten_singletons {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8) (D : Set (omittedLabels S)) :
    (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard ≠ 10 := by
  classical
  intro hCount
  let R := (fourteenOmissionGraph S).induce Dᶜ
  let C := singletonComponents R
  let v (c : C) : omittedLabels S := (singletonComponentVertex c).val
  let f (c : C) : PauliLabel 4 := (v c).val
  have hf : Function.Injective f := fun x y h =>
    singletonComponentVertex_injective (Subtype.ext (Subtype.ext h))
  let _ : Fintype C := Fintype.ofFinite C
  let A := Finset.univ.image f
  have hAc : A.card = 10 := by
    change (Finset.univ.image f).card = 10
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact hCount
  have hA : A ⊆ omittedLabels S := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
    exact (v c).property
  have hComm : ∀ p ∈ A, ∀ q ∈ A, commutationPairing p q = 0 := by
    intro p hp q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    exact not_not.mp (singletonComponentVertex_no_adj x (singletonComponentVertex y))
  exact hbad (four_qubit_uda_fourteen_rank_eight_of_ten_commuting hUDP hcard hRank A hA hAc hComm)

/-- Four component-size patterns remain in the rank-eight fourteen-omission
Tutte reduction. The tuple lists deletions, singletons, nonsingleton
components, and odd nonsingleton components. -/
theorem four_qubit_rank_eight_fourteen_four_graph_patterns {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8) :
    ∃ D : Set (omittedLabels S),
      let R := (fourteenOmissionGraph S).induce Dᶜ
      (D.ncard, (singletonComponents R).ncard, (nonsingletonComponents R).ncard,
        (oddNonsingletonComponents R).ncard) ∈
        ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(5,9,0,0)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  obtain ⟨D, hPatterns⟩ := four_qubit_rank_eight_fourteen_graph_patterns hUDP hbad hcard hRank
  refine ⟨D, ?_⟩
  let R := (fourteenOmissionGraph S).induce Dᶜ
  let row := (D.ncard, (singletonComponents R).ncard, (nonsingletonComponents R).ncard,
    (oddNonsingletonComponents R).ncard)
  change row ∈ ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(4,10,0,0),(5,9,0,0)] :
    List (ℕ × ℕ × ℕ × ℕ)) at hPatterns
  change row ∈ ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(5,9,0,0)] : List (ℕ × ℕ × ℕ × ℕ))
  simp only [List.mem_cons] at hPatterns ⊢
  rcases hPatterns with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact (four_qubit_rank_eight_fourteen_not_ten_singletons hUDP hbad hcard hRank D
      (congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) h)).elim
  · exact Or.inr (Or.inr (Or.inr h))

end BasisCube
end PauliTomography

#print axioms PauliTomography.BasisCube.four_qubit_rank_eight_fourteen_four_graph_patterns
