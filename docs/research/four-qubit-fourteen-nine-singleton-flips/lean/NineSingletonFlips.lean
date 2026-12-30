import FourteenRankEightCommutingClass
import FourteenSparseFlipWalsh

open Finset

namespace PauliTomography
namespace SparsePauli

private theorem omitted_image_subset {S : Set (PauliLabel 4)} (e : PauliLabel 4 ≃ PauliLabel 4)
    {A : Finset (PauliLabel 4)} (hA : A ⊆ omittedLabels S) : A.image e ⊆ omittedLabels (e '' S) := by
  classical
  intro a ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  apply mem_omittedLabels.mpr
  rintro ⟨q, hq, he⟩
  exact (mem_omittedLabels.mp (hA hp)) (e.injective he ▸ hq)
/-- A rank-eight separation with nine mutually commuting omissions has a signed
Pauli chart with nine omitted diagonals. Its nonzero flips form a triangle or
admit a common odd displacement for the retained nontrivial characters. -/
theorem fourteen_rank_eight_nine_commuting_flip_alternatives {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (A : Finset (PauliLabel 4)) (hA : A ⊆ omittedLabels S) (hAc : A.card = 9)
    (hComm : ∀ p ∈ A, ∀ q ∈ A, commutationPairing p q = 0) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, Unitary.conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) =
        s q • pauliObservable (e q)) ∧
      (∀ p q, commutationPairing (e p) (e q) = commutationPairing p q) ∧
      ((omittedLabels (e '' S)).filter (fun p => pauliFlip p = 0)).card = 9 ∧
      ((∃ u ∈ omittedFlips (e '' S), ∃ v ∈ omittedFlips (e '' S), u ≠ v ∧ u+v ∈ omittedFlips (e '' S)) ∨
       (∃ v ∈ omittedFlips (e '' S), ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ e '' S →
          cubeDot w v = 1)) := by
  classical
  let W := Submodule.span (ZMod 2) ((frozenBinaryEquiv 4) '' (A : Set (PauliLabel 4)))
  have hmem (p : PauliLabel 4) (hp : p ∈ A) : frozenBinaryEquiv 4 p ∈ W :=
    Submodule.subset_span ⟨p, hp, rfl⟩
  have hIso : W ≤ (pauliBilinForm 4).orthogonal W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    let L := binaryPairingLinear (frozenBinaryEquiv 4 q)
    have hker : W ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, hp, rfl⟩
      change frozenBinaryPairing (frozenBinaryEquiv 4 q) (frozenBinaryEquiv 4 p) = 0
      rw [← commutationPairing_eq_binary]
      exact hComm q hq p hp
    intro p hp
    rw [pauliBilinForm_apply, frozenBinaryPairing_symm]
    exact hker hp
  have hDim : Module.finrank (ZMod 2) W = 4 := by
    have hMax := Submodule.finrank_mono hIso
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4), binary_finrank] at hMax
    let f : A → W := fun p => ⟨frozenBinaryEquiv 4 p, hmem p p.property⟩
    have hf : Function.Injective f := fun p q h =>
      Subtype.ext ((frozenBinaryEquiv 4).injective (congrArg Subtype.val h))
    have hMin := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, hAc, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hMin
    by_contra hd
    have hSmall : Module.finrank (ZMod 2) W ≤ 3 := by omega
    have hBound := Nat.pow_le_pow_right (by decide : 2 > 0) hSmall
    omega
  obtain ⟨t, ht⟩ := align_dimension_four_isotropic hDim hIso
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  let U := pauliQuarterTurnChain d
  obtain ⟨s, hs, hU⟩ := frozenTransvectionChain_realized d
  have he (q : PauliLabel 4) : frozenBinaryEquiv 4 (e q) =
      binaryTransvectionChain t (frozenBinaryEquiv 4 q) := frozen_transvection_chain_in_binary t q
  have hPreserves (p q : PauliLabel 4) : commutationPairing (e p) (e q) = commutationPairing p q := by
    rw [commutationPairing_eq_binary, he, he, binaryTransvectionChain_preserves,
      ← commutationPairing_eq_binary]
  let S' := e '' S
  let D := A.image e
  have hRank' := (omitted_rank_image_eq e S hPreserves).trans hRank
  have hCard' := (omitted_card_image_eq e S).trans hcard
  have hDsub : D ⊆ omittedLabels S' := omitted_image_subset e hA
  have hDc : D.card = 9 := (Finset.card_image_of_injective _ e.injective).trans hAc
  have hD (q : PauliLabel 4) (hq : q ∈ D) : pauliFlip q = 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    funext i
    change (frozenBinaryEquiv 4 (e p) i).1 = 0
    rw [he]
    exact ht _ (hmem p hp) i
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hbad' : ¬ pauliUDA S' := by
    intro hUDA'
    obtain ⟨H, hH, hPositive, hRankH⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
    let C := Unitary.conjStarAlgAut ℂ (RegisterMatrix 4) U
    have hK := (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
    have hKne : C H ≠ 0 := by
      intro hKzero
      have hHzero : H = 0 := C.injective (hKzero.trans (map_zero C).symm)
      rw [hHzero, Matrix.rank_zero] at hRankH
      omega
    have hKPositive := (positiveCount_unitary_register U H hH.1 hK.1).trans hPositive
    have hKLower := ((pauliUDA_iff_inertia S').mp hUDA' (C H) hK hKne).1
    omega
  let M := (omittedLabels S').filter (fun p => pauliFlip p = 0)
  have hMin : 9 ≤ M.card := by
    rw [← hDc]
    apply Finset.card_le_card
    exact fun p hp => mem_filter.mpr ⟨hDsub hp, hD p hp⟩
  have hCount : M.card = 9 := by
    by_contra hn
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 10 ≤ M.card by omega)
    have hTsub : T ⊆ omittedLabels S' := fun _ hp => (mem_filter.mp (hT hp)).1
    have hTComm : ∀ p ∈ T, ∀ q ∈ T, commutationPairing p q = 0 := by
      intro p hp q hq
      have hq0 := (mem_filter.mp (hT hq)).2
      rw [← diagonalPauli_of_flip_zero q hq0, commutation_diagonalPauli,
        (mem_filter.mp (hT hp)).2]
      simp
    exact hbad' (BasisCube.four_qubit_uda_fourteen_rank_eight_of_ten_commuting hUDP' hCard'
      hRank' T hTsub hTc hTComm)
  refine ⟨U, e, s, hs, hU, hPreserves, hCount, ?_⟩
  by_cases hTriangle : ∀ u ∈ omittedFlips S', ∀ v ∈ omittedFlips S', u ≠ v → u+v ∉ omittedFlips S'
  · exact Or.inr (fourteen_rank_eight_nine_diagonals_common_odd hUDP' hbad' hCard' hRank'
      hCount hTriangle)
  · push Not at hTriangle
    exact Or.inl hTriangle


/-- The nine-singleton Tutte row supplies the commuting labels required by
the flip alternative. -/
theorem fourteen_rank_eight_nine_singletons_flip_alternatives {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (D : Set (omittedLabels S))
    (hCount : (singletonComponents ((fourteenOmissionGraph S).induce Dᶜ)).ncard = 9) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, Unitary.conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) =
        s q • pauliObservable (e q)) ∧
      (∀ p q, commutationPairing (e p) (e q) = commutationPairing p q) ∧
      ((omittedLabels (e '' S)).filter (fun p => pauliFlip p = 0)).card = 9 ∧
      ((∃ u ∈ omittedFlips (e '' S), ∃ v ∈ omittedFlips (e '' S), u ≠ v ∧ u+v ∈ omittedFlips (e '' S)) ∨
       (∃ v ∈ omittedFlips (e '' S), ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ e '' S →
          cubeDot w v = 1)) := by
  classical
  let R := (fourteenOmissionGraph S).induce Dᶜ
  let C := singletonComponents R
  let v (c : C) : omittedLabels S := (singletonComponentVertex c).val
  let f (c : C) : PauliLabel 4 := (v c).val
  have hf : Function.Injective f := fun x y h =>
    singletonComponentVertex_injective (Subtype.ext (Subtype.ext h))
  let _ : Fintype C := Fintype.ofFinite C
  let A := Finset.univ.image f
  have hAc : A.card = 9 := by
    change (Finset.univ.image f).card = 9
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
  exact fourteen_rank_eight_nine_commuting_flip_alternatives hUDP hbad hcard hRank A hA hAc hComm

end SparsePauli
end PauliTomography

#print axioms PauliTomography.SparsePauli.fourteen_rank_eight_nine_commuting_flip_alternatives
#print axioms PauliTomography.SparsePauli.fourteen_rank_eight_nine_singletons_flip_alternatives
