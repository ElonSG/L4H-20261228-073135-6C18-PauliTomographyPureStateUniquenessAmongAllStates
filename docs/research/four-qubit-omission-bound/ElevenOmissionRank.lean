import FourQubitCommutationRank

open Matrix

namespace PauliTomography

/-- The omitted commutation matrix has even rank. -/
theorem omitted_commutation_rank_even {n : ℕ} (S : Set (PauliLabel n)) :
    Even (omittedCommutationMatrix S).rank := by
  classical
  let A := omittedCommutationMatrix S
  have hsymm : ∀ i j, A i j = A j i := fun i j => commutationPairing_symm i.val j.val
  obtain ⟨b, hb⟩ := exists_nonsingular_principal_of_rank A hsymm
  obtain ⟨k, _, hk, _⟩ := exists_matching_of_alternating_det_ne_zero (A.submatrix b b)
    (fun i j => hsymm (b i) (b j)) (fun i => commutationPairing_diag (b i).val) hb
  exact ⟨k, hk.trans (two_mul k)⟩

/-- An eleven-omission four-qubit separation can have commutation rank
at most four. -/
theorem four_qubit_eleven_commutation_rank_le_four
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hbad : ¬pauliUDA S)
    (hcard : (omittedLabels S).card = 11) :
    (omittedCommutationMatrix S).rank ≤ 4 := by
  obtain ⟨k, hk⟩ := omitted_commutation_rank_even S
  by_contra! h
  have h6 : 6 ≤ (omittedCommutationMatrix S).rank := by omega
  have h12 := four_qubit_support_ge_twelve_of_commutation_rank_ge_six hUDP hbad h6
  omega

end PauliTomography

#print axioms PauliTomography.omitted_commutation_rank_even
#print axioms PauliTomography.four_qubit_eleven_commutation_rank_le_four
