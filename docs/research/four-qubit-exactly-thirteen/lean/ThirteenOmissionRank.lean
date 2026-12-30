import FourQubitThirteenOmissionBoundary

open Matrix Finset

namespace PauliTomography

/-- A four-qubit separation at thirteen omissions has pairing rank
four, six or eight and exactly four disjoint anticommuting pairs in the
rank-four case, or in the rank-eight case. -/
theorem four_qubit_exactly_thirteen_rank_possibilities {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 13) :
    (((omittedCommutationMatrix S).rank = 4 ∨ (omittedCommutationMatrix S).rank = 8) ∧
      (∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
        ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) ∨
      (omittedCommutationMatrix S).rank = 6) ∧
    (¬ ∃ f : Fin 5 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) := by
  classical
  constructor
  · have hhigh := commutation_rank_support_bound hUDP hbad
    rw [hcard] at hhigh
    norm_num at hhigh
    have hlt : (omittedCommutationMatrix S).rank < 10 := by
      exact_mod_cast (show ((omittedCommutationMatrix S).rank : ℝ) < 10 by linarith)
    have hlo : 2 < (omittedCommutationMatrix S).rank := by
      by_contra! h
      exact hbad (four_qubit_uda_of_udp_of_commutation_rank_le_two hUDP h)
    obtain ⟨m,hm⟩ := omitted_commutation_rank_even S
    have hr : (omittedCommutationMatrix S).rank = 4 ∨ (omittedCommutationMatrix S).rank = 6 ∨
        (omittedCommutationMatrix S).rank = 8 := by omega
    rcases hr with h4 | h6 | h8
    · left
      refine ⟨Or.inl h4,?_⟩
      by_contra hn
      exact hbad (four_qubit_uda_rank_four_of_no_four_pairs hUDP h4 hn)
    · exact Or.inr h6
    · left
      refine ⟨Or.inr h8,?_⟩
      let A := omittedCommutationMatrix S
      have hA : ∀ i j, A i j = A j i := fun i j => commutationPairing_symm i.val j.val
      obtain ⟨b,hb⟩ := exists_nonsingular_principal_of_rank A hA
      obtain ⟨k,u,hk,hu⟩ := exists_matching_of_alternating_det_ne_zero (A.submatrix b b)
        (fun i j => hA (b i) (b j)) (fun i => commutationPairing_diag (b i).val) hb
      change A.rank = 8 at h8
      have hk4 : 4 ≤ k := by omega
      let e := ((Fin.castLEEmb hk4).prodMap (Function.Embedding.refl Bool)).trans
        (u.trans (b.trans (Function.Embedding.subtype _)))
      refine ⟨e,fun i => mem_omittedLabels.mp (b (u (Fin.castLEEmb hk4 i.1,i.2))).property,?_⟩
      intro i
      rw [commutationPairing_symm]
      exact hu (Fin.castLEEmb hk4 i)
  · rintro ⟨f,hf,hp⟩
    obtain ⟨H,hH,hpos,hR,hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
    have h := matched_support_gt_half_dimension (omittedLabels S)
      (fun p => (observableCoordinate H p).re) hH.1 hform hH.2.1 hpos hR 5 f
      (fun u => mem_omittedLabels.mpr (hf u))
      (fun i => observables_anticommute_of_nonzero_pairing _ _ (hp i))
    rw [hcard] at h
    norm_num at h

end PauliTomography

#print axioms PauliTomography.four_qubit_exactly_thirteen_rank_possibilities
