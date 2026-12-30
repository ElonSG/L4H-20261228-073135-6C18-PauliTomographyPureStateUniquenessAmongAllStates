import FourteenIndependentFlipCube
import FourteenFrozenBoundary

open Finset

namespace PauliTomography
namespace BasisCube

private theorem omitted_image_subset {S : Set (PauliLabel 4)} (e : PauliLabel 4 ≃ PauliLabel 4)
    {A : Finset (PauliLabel 4)} (hA : A ⊆ omittedLabels S) : A.image e ⊆ omittedLabels (e '' S) := by
  classical
  intro a ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  apply mem_omittedLabels.mpr
  rintro ⟨q, hq, he⟩
  exact (mem_omittedLabels.mp (hA hp)) (e.injective he ▸ hq)

/-- A fourteen-omission four-qubit family of commutation rank eight
with ten pairwise commuting omissions satisfies UDP implies UDA. -/
theorem four_qubit_uda_fourteen_rank_eight_of_ten_commuting {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (A : Finset (PauliLabel 4)) (hA : A ⊆ omittedLabels S) (hAc : A.card = 10)
    (hComm : ∀ p ∈ A, ∀ q ∈ A, commutationPairing p q = 0) : pauliUDA S := by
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
  have hDc : D.card = 10 := (Finset.card_image_of_injective _ e.injective).trans hAc
  have hD (q : PauliLabel 4) (hq : q ∈ D) : pauliFlip q = 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    funext i
    change (frozenBinaryEquiv 4 (e p) i).1 = 0
    rw [he]
    exact ht _ (hmem p hp) i
  have hJ : ((omittedLabels S') \ D).card = 4 := by
    rw [Finset.card_sdiff_of_subset hDsub, hCard', hDc]
  obtain ⟨q, B, hq, hB⟩ :=
    rank_eight_complement_flips_basis hRank' (Function.Embedding.refl (Fin 4)) D
      (fun p hp i => congrFun (hD p hp) i) hJ
  have hB' (i : Fin 4) : B i = pauliFlip (q i) := funext (hB i)
  have hIndependent : LinearIndependent (ZMod 2) (fun i => pauliFlip (q i)) := by
    have hFamily : (fun i => pauliFlip (q i)) = B := funext (fun i => (hB' i).symm)
    rw [hFamily]
    exact B.linearIndependent
  have hPart : omittedLabels S' = D ∪ univ.image q := by
    rw [hq, Finset.union_sdiff_of_subset hDsub]
  have hUDA' := four_qubit_uda_fourteen_independent_flip_cube
    ((pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP) hCard' D q hD hIndependent hPart
  by_contra hbad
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

end BasisCube
end PauliTomography

#print axioms PauliTomography.BasisCube.four_qubit_uda_fourteen_rank_eight_of_ten_commuting
