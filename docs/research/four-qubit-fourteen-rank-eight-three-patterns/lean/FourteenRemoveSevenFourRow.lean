import FourteenAllActiveShapes
import FourteenRankEightFourPatterns

open Finset

namespace PauliTomography
namespace FourteenDiamond

/-- The Tutte row with three deletions, seven singletons and one
four-vertex component is impossible at rank eight and fourteen omissions. -/
theorem fourteen_rank_eight_uda_of_seven_singletons_and_one_other {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (D : Set (omittedLabels S)) (hDelete : D.ncard = 3)
    (hSeven : (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 7)
    (hOne : (nonsingletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 1) :
    pauliUDA S := by
  classical
  let R := (fourteenOmissionGraph S).induce Dᶜ
  let _ : Fintype (Dᶜ : Set (omittedLabels S)) := Fintype.ofFinite _
  let _ : Fintype R.ConnectedComponent := Fintype.ofFinite _
  have hVertices : Fintype.card (Dᶜ : Set (omittedLabels S)) = 11 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, hDelete,
      Nat.card_eq_fintype_card, Fintype.card_coe, hCard]
  obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp hOne
  have hComponents : Fintype.card R.ConnectedComponent = 8 := by
    have h := Set.ncard_add_ncard_compl (singletonComponents R)
    rw [← nonsingletonComponents, hSeven, hOne, Nat.card_eq_fintype_card] at h
    exact h.symm
  have hCSize : c.supp.ncard = 4 := by
    have hSum := component_sum_card R
    rw [hVertices] at hSum
    have hOther (d : R.ConnectedComponent) (hd : d ∈ univ.erase c) : d.supp.ncard = 1 := by
      by_contra! hn
      have hN : d ∈ nonsingletonComponents R := hn
      rw [hc] at hN
      exact (mem_erase.mp hd).1 (Set.mem_singleton_iff.mp hN)
    have h7 : (∑ d ∈ univ.erase c, d.supp.ncard) = 7 := by
      rw [sum_congr rfl (fun d hd => hOther d hd), sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem (mem_univ c), card_univ, hComponents]
    have hPart := sum_erase_add (f := fun d : R.ConnectedComponent => d.supp.ncard)
      univ (mem_univ c)
    rw [h7, hSum] at hPart
    omega
  let _ : Fintype c.supp := Fintype.ofFinite c.supp
  have hCard4 : Fintype.card c.supp = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hCSize]
  let e : Fin 4 ≃ c.supp := (Fintype.equivFinOfCardEq hCard4).symm
  let q := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hNeighbor (i : Fin 4) : ∃ j, R.Adj (q i) (q j) := by
    let v := e i
    have hOther : ∃ w ∈ c.supp, w ≠ v.val := by
      by_contra! h
      have he : c.supp = {v.val} := by
        ext w
        exact ⟨fun hw => h w hw, fun hw => (Set.mem_singleton_iff.mp hw).symm ▸ v.property⟩
      rw [he, Set.ncard_singleton] at hCSize
      omega
    obtain ⟨w,hw,hne⟩ := hOther
    obtain ⟨walk⟩ := c.reachable_of_mem_supp v.property hw
    cases walk with
    | nil => exact (hne rfl).elim
    | @cons _ y _ edge tail =>
      have hy : y ∈ c.supp := by
        have hv := v.property
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
        exact (Quot.sound edge.reachable).symm.trans hv
      let j := e.symm ⟨y,hy⟩
      refine ⟨j, ?_⟩
      have hq : q j = y := congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
      rw [hq]
      exact edge
  exact fourteen_rank_eight_uda_of_induced_four_without_isolates hUDP hCard hRank D hSeven q hNeighbor

/-- A rank-eight fourteen-omission separation requires one of the
three remaining Tutte rows. -/
theorem four_qubit_rank_eight_fourteen_three_graph_patterns {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8) :
    ∃ D : Set (omittedLabels S),
      let R := (fourteenOmissionGraph S).induce Dᶜ
      (D.ncard, (singletonComponents R).ncard, (nonsingletonComponents R).ncard,
        (oddNonsingletonComponents R).ncard) ∈
        ([(3,6,1,1),(4,7,1,1),(5,9,0,0)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  obtain ⟨D, hPatterns⟩ := BasisCube.four_qubit_rank_eight_fourteen_four_graph_patterns hUDP hbad hCard hRank
  refine ⟨D, ?_⟩
  let R := (fourteenOmissionGraph S).induce Dᶜ
  let row := (D.ncard, (singletonComponents R).ncard, (nonsingletonComponents R).ncard,
    (oddNonsingletonComponents R).ncard)
  change row ∈ ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(5,9,0,0)] : List (ℕ × ℕ × ℕ × ℕ)) at hPatterns
  change row ∈ ([(3,6,1,1),(4,7,1,1),(5,9,0,0)] : List (ℕ × ℕ × ℕ × ℕ))
  simp only [List.mem_cons] at hPatterns ⊢
  rcases hPatterns with h | h | h | h
  · exact Or.inl h
  · exact (hbad (fourteen_rank_eight_uda_of_seven_singletons_and_one_other hUDP hCard hRank D
      (congrArg Prod.fst h) (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => r.2.1) h)
      (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.1) h))).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.four_qubit_rank_eight_fourteen_three_graph_patterns
