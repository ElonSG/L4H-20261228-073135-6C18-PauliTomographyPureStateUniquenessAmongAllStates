import MatchedPauliInertia
import AlternatingMatching

open Matrix

namespace PauliTomography

/-- Six distinct omitted labels with an invertible alternating matrix of
anticommutation edges are incompatible with an eleven-omission separation. -/
theorem four_qubit_support_ge_twelve_of_alternating_submatrix
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hbad : ¬pauliUDA S)
    (p : Fin 6 ↪ PauliLabel 4) (hp : ∀ i, p i ∉ S)
    (A : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hsymm : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0) (hn : A.det ≠ 0)
    (hanti : ∀ i j, A i j ≠ 0 →
      pauliObservable (p i) * pauliObservable (p j) +
        pauliObservable (p j) * pauliObservable (p i) = 0) :
    12 ≤ (omittedLabels S).card := by
  obtain ⟨e, he⟩ := three_disjoint_pairs_of_alternating_det_ne_zero A hsymm hdiag hn
  obtain ⟨H, hH, hpos, hrank, hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
  apply four_qubit_support_ge_twelve_of_three_pairs (omittedLabels S)
    (fun q => (observableCoordinate H q).re) hH.1 hform hH.2.1 hpos hrank (e.trans p)
  · intro z
    exact mem_omittedLabels.mpr (hp (e z))
  · intro i
    have h := hanti (e (i, true)) (e (i, false)) (he i)
    simpa only [Function.Embedding.trans_apply, add_comm] using h

end PauliTomography

#print axioms PauliTomography.four_qubit_support_ge_twelve_of_alternating_submatrix
