import FourteenDiamondGraph
import FourteenStarRadius

namespace PauliTomography
namespace FourteenDiamond

/-- The edges of a three-leaf star owned by centre vertex 3. -/
def StarEdge (i j : Fin 4) : Prop := (i = 3 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 3)

private theorem star_radius_bound : FourBlockRadiusBound StarEdge := by
  intro p c z hPair hInj hc
  have h01 : p 0 = p 1 :=
    not_not.mp (fun hn => (by unfold StarEdge; decide : ¬ StarEdge 0 1) ((hPair 0 1).mp hn))
  have h02 : p 0 = p 2 :=
    not_not.mp (fun hn => (by unfold StarEdge; decide : ¬ StarEdge 0 2) ((hPair 0 2).mp hn))
  have h03 : p 0 ≠ p 3 := (hPair 0 3).mpr (by unfold StarEdge; decide)
  have h12 : p 1 = p 2 := h01.symm.trans h02
  have hz01 : z 0 ≠ z 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hInj (Prod.ext h01 h))
  have hz02 : z 0 ≠ z 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (hInj (Prod.ext h02 h))
  have hz12 : z 1 ≠ z 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (hInj (Prod.ext h12 h))
  obtain ⟨R, hR, hPos, hMax, hMass⟩ := star_four_term_radius p c z h01 h02 h03 hz01 hz02 hz12 (hc 3)
  exact ⟨R, hR, hPos, hMax, Or.inr hMass⟩

/-- In the Tutte geometry with seven singletons and an induced three-leaf
star after deletion, rank-eight fourteen-omission separation is impossible. -/
theorem fourteen_rank_eight_uda_of_induced_star {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (D : Set (omittedLabels S))
    (hSeven : (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 7)
    (q : Fin 4 ↪ (Dᶜ : Set (omittedLabels S)))
    (hStar : ∀ i j, ((fourteenOmissionGraph S).induce Dᶜ).Adj (q i) (q j) ↔ StarEdge i j) :
    pauliUDA S :=
  fourteen_rank_eight_uda_of_induced_four hUDP hCard hRank D hSeven q StarEdge hStar
    (by unfold StarEdge; decide) star_radius_bound

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.fourteen_rank_eight_uda_of_induced_star
