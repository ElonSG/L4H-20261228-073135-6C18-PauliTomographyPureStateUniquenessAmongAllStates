import PauliCommutationForm
import SymmetricPrincipalRank

open Matrix

namespace PauliTomography

/-- The finite commutation matrix on all omitted labels. -/
noncomputable def omittedCommutationMatrix {n : ℕ} (S : Set (PauliLabel n)) :
    Matrix (omittedLabels S) (omittedLabels S) (ZMod 2) :=
  Matrix.of fun i j => commutationPairing i.val j.val

/-- A four-qubit counterexample whose omitted commutation matrix has rank
at least six needs at least twelve omissions. -/
theorem four_qubit_support_ge_twelve_of_commutation_rank_ge_six
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hbad : ¬pauliUDA S)
    (hrank : 6 ≤ (omittedCommutationMatrix S).rank) :
    12 ≤ (omittedLabels S).card := by
  classical
  let A := omittedCommutationMatrix S
  have hsymm : ∀ i j, A i j = A j i := fun i j => commutationPairing_symm i.val j.val
  obtain ⟨b, hb⟩ := exists_nonsingular_principal_of_rank A hsymm
  let B := A.submatrix b b
  obtain ⟨k, u, hk, hu⟩ := exists_matching_of_alternating_det_ne_zero B
    (fun i j => hsymm (b i) (b j)) (fun i => commutationPairing_diag (b i).val) hb
  have hk₀ : 3 ≤ k := by
    change 6 ≤ A.rank at hrank
    omega
  let e : Fin 3 × Bool ↪ PauliLabel 4 :=
    ((Fin.castLEEmb hk₀).prodMap (Function.Embedding.refl Bool)).trans
      (u.trans (b.trans (Function.Embedding.subtype _)))
  obtain ⟨H, hH, hpos, hr, hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
  apply four_qubit_support_ge_twelve_of_three_pairs (omittedLabels S)
    (fun q => (observableCoordinate H q).re) hH.1 hform hH.2.1 hpos hr e
  · intro z
    exact (b (u (Fin.castLEEmb hk₀ z.1, z.2))).property
  · intro i
    have hne : commutationPairing (e (i, true)) (e (i, false)) ≠ 0 :=
      hu (Fin.castLEEmb hk₀ i)
    have heq := observables_anticommute_of_nonzero_pairing _ _ hne
    simpa only [add_comm] using heq

end PauliTomography

#print axioms PauliTomography.four_qubit_support_ge_twelve_of_commutation_rank_ge_six
