import FrozenFibrePairing

open Matrix Finset Unitary

namespace PauliTomography

/-- The rank-four physical reduction when two independent commuting
directions centralize every omitted label. -/
theorem pauliUDA_of_udp_rank_four_with_central_pair {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : 4 ≤ (omittedCommutationMatrix S).rank)
    (hNo : ¬∃ f : Fin 3 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0)
    (a b : BinaryPauli 4) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hpair : frozenBinaryPairing a b = 0)
    (hcomm : ∀ q ∉ S,
      frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0) :
    pauliUDA S := by
  obtain ⟨U,e,s,hs,hU,hform,hpres⟩ :=
    exists_central_clifford_alignment a b ha hb hab hpair hcomm
  have he (p q : PauliLabel 4) : commutationPairing (e p) (e q) = commutationPairing p q := by
    simp only [commutationPairing_eq_binary, hpres]
  exact pauliUDA_of_udp_transported_central_normal_form hUDP U e s hs hU hform
    (no_three_physical_fibre_pairs_of_original e he hNo)
    (physical_active_span_of_original_rank_four e he hform hrank)

end PauliTomography

#print axioms PauliTomography.pauliUDA_of_udp_rank_four_with_central_pair
