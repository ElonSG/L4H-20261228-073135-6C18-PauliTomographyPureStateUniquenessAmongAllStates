import FourteenDiamondGraph
import FourteenSquareRadius

namespace PauliTomography
namespace FourteenDiamond

/-- The bipartition of the four-cycle is {0,1} and {2,3}. -/
def SquareEdge (i j : Fin 4) : Prop := (i.val < 2) ≠ (j.val < 2)

private theorem square_radius_bound : FourBlockRadiusBound SquareEdge := by
  intro p c z hPair hInj hc
  have h01 : p 0 = p 1 :=
    not_not.mp (fun hn => (by unfold SquareEdge; decide : ¬ SquareEdge 0 1) ((hPair 0 1).mp hn))
  have h23 : p 2 = p 3 :=
    not_not.mp (fun hn => (by unfold SquareEdge; decide : ¬ SquareEdge 2 3) ((hPair 2 3).mp hn))
  have h02 : p 0 ≠ p 2 := (hPair 0 2).mpr (by unfold SquareEdge; decide)
  have hz01 : z 0 ≠ z 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hInj (Prod.ext h01 h))
  have hz23 : z 2 ≠ z 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (hInj (Prod.ext h23 h))
  exact cycle_four_term_radius p c z h01 h23 h02 hz01 hz23 (hc 0)

/-- The four-cycle is impossible alongside seven singleton components
in a rank-eight fourteen-omission separation. -/
theorem fourteen_rank_eight_uda_of_induced_square {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (D : Set (omittedLabels S))
    (hSeven : (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 7)
    (q : Fin 4 ↪ (Dᶜ : Set (omittedLabels S)))
    (hSquare : ∀ i j, ((fourteenOmissionGraph S).induce Dᶜ).Adj (q i) (q j) ↔ SquareEdge i j) :
    pauliUDA S :=
  fourteen_rank_eight_uda_of_induced_four hUDP hCard hRank D hSeven q SquareEdge hSquare
    (by unfold SquareEdge; decide) square_radius_bound

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.fourteen_rank_eight_uda_of_induced_square
