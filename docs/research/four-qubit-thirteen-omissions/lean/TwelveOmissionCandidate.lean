import FourQubitOmissionBoundary

open Matrix Finset

namespace PauliTomography

/-- Every finite frozen Pauli separation obeys the half-dimension bound
with the entire alternating commutation rank included. -/
theorem commutation_rank_support_bound {n : ℕ} {S : Set (PauliLabel n)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) :
    (2 : ℝ)^n + (omittedCommutationMatrix S).rank < 2 * (omittedLabels S).card := by
  classical
  let A := omittedCommutationMatrix S
  have hsymm : ∀ i j, A i j = A j i := fun i j => commutationPairing_symm i.val j.val
  obtain ⟨b,hb⟩ := exists_nonsingular_principal_of_rank A hsymm
  obtain ⟨k,u,hk,hu⟩ := exists_matching_of_alternating_det_ne_zero (A.submatrix b b)
    (fun i j => hsymm (b i) (b j)) (fun i => commutationPairing_diag (b i).val) hb
  let e : Fin k × Bool ↪ PauliLabel n := u.trans (b.trans (Function.Embedding.subtype _))
  obtain ⟨H,hH,hpos,hr,hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
  have ht := matched_support_gt_half_dimension (omittedLabels S)
    (fun q => (observableCoordinate H q).re) hH.1 hform hH.2.1 hpos hr k e
    (fun i => (b (u i)).property)
    (fun i => by
      have hne : commutationPairing (e (i,true)) (e (i,false)) ≠ 0 := hu i
      simpa only [add_comm] using observables_anticommute_of_nonzero_pairing _ _ hne)
  have he : ((omittedCommutationMatrix S).rank : ℝ) = 2 * (k : ℝ) := by
    exact_mod_cast (show (omittedCommutationMatrix S).rank = 2 * k from hk)
  rwa [he]

/-- At the first four-qubit omission count that can admit a separation,
the commutation rank must be four or six. -/
theorem four_qubit_exactly_twelve_rank_four_or_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card = 12) :
    (omittedCommutationMatrix S).rank = 4 ∨ (omittedCommutationMatrix S).rank = 6 := by
  have hhigh := commutation_rank_support_bound hUDP hbad
  rw [hcard] at hhigh
  norm_num at hhigh
  have hlt : (omittedCommutationMatrix S).rank < 8 := by
    exact_mod_cast (show ((omittedCommutationMatrix S).rank : ℝ) < 8 by linarith)
  have hlo : ¬(omittedCommutationMatrix S).rank ≤ 2 :=
    fun hlo => hbad (four_qubit_uda_of_udp_of_commutation_rank_le_two hUDP hlo)
  obtain ⟨k,hk⟩ := omitted_commutation_rank_even S
  omega

/-- At twelve omissions, a four-qubit separation must have three
disjoint anticommuting pairs. Four such pairs are impossible there. -/
theorem four_qubit_exactly_twelve_has_three_pairs {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card = 12) :
    (∃ e : Fin 3 × Bool ↪ PauliLabel 4, (∀ u, e u ∉ S) ∧
      ∀ i, commutationPairing (e (i,false)) (e (i,true)) ≠ 0) ∧
    (¬∃ e : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, e u ∉ S) ∧
      ∀ i, commutationPairing (e (i,false)) (e (i,true)) ≠ 0) := by
  classical
  constructor
  · by_contra hn
    rcases four_qubit_exactly_twelve_rank_four_or_six hUDP hbad hcard with hr | hr
    · have hc : ∃ a b : BinaryPauli 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ frozenBinaryPairing a b = 0 ∧
          ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
            frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0 := by
        by_cases hspan : 6 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)
        · exact exists_central_pair_of_rank_gap S (by omega)
        · exact exists_central_pair_of_small_span S (by omega)
      obtain ⟨a,b,ha,hb,hab,hp,hcomm⟩ := hc
      exact hbad (pauliUDA_of_udp_rank_four_with_central_pair hUDP hr.ge hn a b ha hb hab hp hcomm)
    · let M := omittedCommutationMatrix S
      have hsymm : ∀ i j, M i j = M j i := fun i j => commutationPairing_symm i.val j.val
      obtain ⟨b,hb⟩ := exists_nonsingular_principal_of_rank M hsymm
      obtain ⟨k,u,hk,hu⟩ := exists_matching_of_alternating_det_ne_zero (M.submatrix b b)
        (fun i j => hsymm (b i) (b j)) (fun i => commutationPairing_diag (b i).val) hb
      change M.rank = 6 at hr
      have hk3 : 3 ≤ k := by omega
      let e := ((Fin.castLEEmb hk3).prodMap (Function.Embedding.refl Bool)).trans
        (u.trans (b.trans (Function.Embedding.subtype _)))
      apply hn
      refine ⟨e, fun z => mem_omittedLabels.mp (b (u (Fin.castLEEmb hk3 z.1,z.2))).property, ?_⟩
      intro i
      rw [commutationPairing_symm]
      exact hu (Fin.castLEEmb hk3 i)
  · rintro ⟨e,he,hpair⟩
    obtain ⟨H,hH,hpos,hr,hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
    have h := matched_support_gt_half_dimension (omittedLabels S)
      (fun q => (observableCoordinate H q).re) hH.1 hform hH.2.1 hpos hr 4 e
      (fun q => mem_omittedLabels.mpr (he q))
      (fun i => observables_anticommute_of_nonzero_pairing _ _ (hpair i))
    rw [hcard] at h
    norm_num at h

end PauliTomography

#print axioms PauliTomography.commutation_rank_support_bound
#print axioms PauliTomography.four_qubit_exactly_twelve_rank_four_or_six
#print axioms PauliTomography.four_qubit_exactly_twelve_has_three_pairs
