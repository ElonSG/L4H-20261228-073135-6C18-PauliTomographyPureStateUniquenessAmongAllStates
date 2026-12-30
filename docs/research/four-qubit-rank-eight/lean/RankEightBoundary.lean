import RankEightAlign
import RankEightSingleActive
import RankSixThreePairs
import Mathlib.FieldTheory.Finiteness

open Finset Unitary

set_option maxRecDepth 1024

namespace PauliTomography

private abbrev binarySpan (A : Finset (PauliLabel 4)) :=
  Submodule.span (ZMod 2) ((frozenBinaryEquiv 4) '' (A : Set (PauliLabel 4)))

private theorem binary_mem_span (A : Finset (PauliLabel 4)) {q : PauliLabel 4} (hq : q ∈ A) :
    frozenBinaryEquiv 4 q ∈ binarySpan A :=
  Submodule.subset_span ⟨q,hq,rfl⟩

private theorem binary_mem_orthogonal (A : Finset (PauliLabel 4)) {q : PauliLabel 4}
    (h : ∀ p ∈ A, commutationPairing p q = 0) :
    frozenBinaryEquiv 4 q ∈ (pauliBilinForm 4).orthogonal (binarySpan A) := by
  let L := binaryPairingLinear (frozenBinaryEquiv 4 q)
  have hSpan : binarySpan A ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    change frozenBinaryPairing (frozenBinaryEquiv 4 q) (frozenBinaryEquiv 4 p) = 0
    rw [← commutationPairing_eq_binary,commutationPairing_symm]
    exact h p hp
  intro x hx
  rw [pauliBilinForm_apply,frozenBinaryPairing_symm]
  exact hSpan hx

private theorem binary_span_isotropic (A : Finset (PauliLabel 4))
    (h : ∀ p ∈ A, ∀ q ∈ A, commutationPairing p q = 0) :
    binarySpan A ≤ (pauliBilinForm 4).orthogonal (binarySpan A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q,hq,rfl⟩
  exact binary_mem_orthogonal A (fun p hp => h p hp q hq)

private theorem binary_span_card_lower (A : Finset (PauliLabel 4)) (h0 : (0 : PauliLabel 4) ∉ A) :
    A.card + 1 ≤ 2 ^ Module.finrank (ZMod 2) (binarySpan A) := by
  classical
  let e : A → binarySpan A := fun p => ⟨frozenBinaryEquiv 4 p.val,binary_mem_span A p.property⟩
  have hi : Function.Injective e := fun p q h =>
    Subtype.ext ((frozenBinaryEquiv 4).injective (congrArg Subtype.val h))
  let D := univ.image e
  have hD : D.card = A.card := by
    rw [show D = univ.image e from rfl,Finset.card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  have hz : 0 ∉ D := by
    intro h
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
    have hp : frozenBinaryEquiv 4 p.val = 0 := congrArg Subtype.val he
    have hp0 : p.val = 0 := (frozenBinaryEquiv 4).injective hp
    exact h0 (hp0 ▸ p.property)
  have hcard := Finset.card_le_univ (insert 0 D)
  rw [card_insert_of_notMem hz,hD,Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card] at hcard
  exact hcard

private theorem binary_span_finrank_le_four (A : Finset (PauliLabel 4))
    (h : binarySpan A ≤ (pauliBilinForm 4).orthogonal (binarySpan A)) :
    Module.finrank (ZMod 2) (binarySpan A) ≤ 4 := by
  have hd := Submodule.finrank_mono h
  rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4),binary_finrank] at hd
  omega

private theorem binary_span_finrank_seven (A J : Finset (PauliLabel 4))
    (hA : A.card = 7) (hJ : J.card = 3) (h0 : (0 : PauliLabel 4) ∉ A)
    (hComm : ∀ a ∈ A, ∀ b ∈ A ∪ J, commutationPairing a b = 0)
    (hAdj : ∀ a ∈ J, ∃ b ∈ J, commutationPairing a b ≠ 0) :
    Module.finrank (ZMod 2) (binarySpan A) = 3 := by
  have hIso := binary_span_isotropic A (fun p hp q hq => hComm p hp q (mem_union_left _ hq))
  have hDim := binary_span_finrank_le_four A hIso
  have hLower := binary_span_card_lower A h0
  rw [hA] at hLower
  by_contra h
  rcases (show Module.finrank (ZMod 2) (binarySpan A) ≤ 2 ∨
      Module.finrank (ZMod 2) (binarySpan A) = 4 by omega) with h2 | h4
  · have hh := Nat.pow_le_pow_right (by decide : 2 > 0) h2
    omega
  · have hOrth : binarySpan A = (pauliBilinForm 4).orthogonal (binarySpan A) := by
      apply Submodule.eq_of_le_of_finrank_le hIso
      rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4),binary_finrank,h4]
    have hj (p : PauliLabel 4) (hp : p ∈ J) : frozenBinaryEquiv 4 p ∈ binarySpan A :=
      hOrth.symm ▸ binary_mem_orthogonal A (fun a ha => hComm a ha p (mem_union_right _ hp))
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    obtain ⟨q,hq,hpq⟩ := hAdj p hp
    apply hpq
    rw [commutationPairing_eq_binary,← pauliBilinForm_apply]
    exact (hIso (hj q hq)) _ (hj p hp)

private theorem binary_span_finrank_nine (A : Finset (PauliLabel 4))
    (hA : A.card = 9) (h0 : (0 : PauliLabel 4) ∉ A)
    (hIso : binarySpan A ≤ (pauliBilinForm 4).orthogonal (binarySpan A)) :
    Module.finrank (ZMod 2) (binarySpan A) = 4 := by
  have hDim := binary_span_finrank_le_four A hIso
  have hLower := binary_span_card_lower A h0
  rw [hA] at hLower
  by_contra h
  have h3 : Module.finrank (ZMod 2) (binarySpan A) ≤ 3 := by omega
  have hh := Nat.pow_le_pow_right (by decide : 2 > 0) h3
  omega

private theorem omitted_image_sub {S : Set (PauliLabel 4)} (e : PauliLabel 4 ≃ PauliLabel 4)
    {A : Finset (PauliLabel 4)} (hA : A ⊆ omittedLabels S) : A.image e ⊆ omittedLabels (e '' S) := by
  classical
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  apply mem_omittedLabels.mpr
  rintro ⟨q,hq,he⟩
  exact (mem_omittedLabels.mp (hA hp)) (e.injective he ▸ hq)

private theorem transvection_preserves_pairing (t : List (BinaryPauli 4))
    (p q : PauliLabel 4) :
    commutationPairing
      (frozenTransvectionChain (t.map (frozenBinaryEquiv 4).symm) p)
      (frozenTransvectionChain (t.map (frozenBinaryEquiv 4).symm) q) =
      commutationPairing p q := by
  rw [commutationPairing_eq_binary, frozen_transvection_chain_in_binary,
    frozen_transvection_chain_in_binary,binaryTransvectionChain_preserves,← commutationPairing_eq_binary]

private theorem seven_triple_no_one_positive {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hC : (omittedLabels S).card = 13)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (hId : (0 : PauliLabel 4) ∈ S)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hPos : positiveCount hH.1 = 1)
    (A J : Finset (PauliLabel 4))
    (hA : A ⊆ omittedLabels S) (hJ : J ⊆ omittedLabels S)
    (hAc : A.card = 7) (hJc : J.card = 3) (hDis : Disjoint A J)
    (hComm : ∀ a ∈ A, ∀ b ∈ A ∪ J, commutationPairing a b = 0)
    (hAdj : ∀ a ∈ J, ∃ b ∈ J, commutationPairing a b ≠ 0) : False := by
  classical
  have h0 : (0 : PauliLabel 4) ∉ A := fun h => (mem_omittedLabels.mp (hA h)) hId
  have hIso := binary_span_isotropic A (fun p hp q hq => hComm p hp q (mem_union_left _ hq))
  obtain ⟨t,_,hFirst,hAxes⟩ :=
    align_dimension_three_isotropic_tail_with_axes (binary_span_finrank_seven A J hAc hJc h0 hComm hAdj) hIso
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  let U := pauliQuarterTurnChain d
  obtain ⟨s,hs,hU⟩ := frozenTransvectionChain_realized d
  have he (q : PauliLabel 4) : frozenBinaryEquiv 4 (e q) =
      binaryTransvectionChain t (frozenBinaryEquiv 4 q) := frozen_transvection_chain_in_binary t q
  have hTail (q : PauliLabel 4) (hq : q ∈ A ∪ J) (i : Fin 3) : pauliFlip (e q) i.succ = 0 := by
    have hqComm := binary_mem_orthogonal A (fun a ha => hComm a ha q hq)
    obtain ⟨x,hx,hx'⟩ := hAxes i
    have hqx : frozenBinaryPairing (frozenBinaryEquiv 4 q) x = 0 := by
      rw [frozenBinaryPairing_symm,← pauliBilinForm_apply]
      exact hqComm x hx
    change (frozenBinaryEquiv 4 (e q) i.succ).1 = 0
    rw [← rankEightZ_pairing,he,← hx',binaryTransvectionChain_preserves]
    exact hqx
  have hA0' (a : PauliLabel 4) (ha : a ∈ A.image e) : a 0 = 0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    apply letterBinary.injective
    change frozenBinaryEquiv 4 (e p) 0 = 0
    rw [he]
    exact hFirst _ (binary_mem_span A hp)
  have hTail' (a : PauliLabel 4) (ha : a ∈ A.image e ∪ J.image e) (i : Fin 3) :
      pauliFlip a i.succ = 0 := by
    rw [← Finset.image_union] at ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
    exact hTail q hq i
  have hAdj' (a : PauliLabel 4) (ha : a ∈ J.image e) :
      ∃ b ∈ J.image e, commutationPairing a b ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,hpq⟩ := hAdj p hp
    exact ⟨e q,Finset.mem_image_of_mem _ hq,fun h => hpq ((transvection_preserves_pairing t p q).symm.trans h)⟩
  have hDis' : Disjoint (A.image e) (J.image e) := by
    rw [Finset.disjoint_left] at hDis ⊢
    intro q ha hj
    obtain ⟨p,hp,hpe⟩ := Finset.mem_image.mp ha
    obtain ⟨p',hp',hpe'⟩ := Finset.mem_image.mp hj
    exact hDis hp ((e.injective (hpe.trans hpe'.symm)).symm ▸ hp')
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hK : InMeasurementKernel (e '' S) K := (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hKpos := (positiveCount_unitary_register U H hH.1 hK.1).trans hPos
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hRank' := (omitted_rank_image_eq e S (transvection_preserves_pairing t)).trans hRank
  have hC' := (omitted_card_image_eq e S).trans hC
  exact rank_eight_aligned_seven_triple_no_one_positive hUDP' hC' hRank' hK
    (A.image e) (J.image e) (omitted_image_sub e hA) (omitted_image_sub e hJ)
    ((card_image_of_injective _ e.injective).trans hAc) ((card_image_of_injective _ e.injective).trans hJc)
    hDis' hA0' hTail' hAdj' hKpos

private theorem nine_commuting_no_one_positive {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hC : (omittedLabels S).card = 13)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (hId : (0 : PauliLabel 4) ∈ S)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hPos : positiveCount hH.1 = 1)
    (A : Finset (PauliLabel 4)) (hA : A ⊆ omittedLabels S) (hAc : A.card = 9)
    (hComm : ∀ a ∈ A, ∀ b ∈ A, commutationPairing a b = 0) : False := by
  classical
  have h0 : (0 : PauliLabel 4) ∉ A := fun h => (mem_omittedLabels.mp (hA h)) hId
  have hIso := binary_span_isotropic A hComm
  obtain ⟨t,hFlip⟩ := align_dimension_four_isotropic (binary_span_finrank_nine A hAc h0 hIso) hIso
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  let U := pauliQuarterTurnChain d
  obtain ⟨s,hs,hU⟩ := frozenTransvectionChain_realized d
  have he (q : PauliLabel 4) : frozenBinaryEquiv 4 (e q) =
      binaryTransvectionChain t (frozenBinaryEquiv 4 q) := frozen_transvection_chain_in_binary t q
  have hD (q : PauliLabel 4) (hq : q ∈ A.image e) : pauliFlip q = 0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    funext i
    change (frozenBinaryEquiv 4 (e p) i).1 = 0
    rw [he]
    exact hFlip _ (binary_mem_span A hp) i
  have he0 : e 0 = 0 := by
    apply (frozenBinaryEquiv 4).injective
    rw [he]
    obtain ⟨L,hL⟩ := binaryTransvectionChain_linear t
    change binaryTransvectionChain t 0 = 0
    rw [← hL,map_zero]
  have hId' : (0 : PauliLabel 4) ∈ e '' S := ⟨0,hId,he0⟩
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hK : InMeasurementKernel (e '' S) K := (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hKpos := (positiveCount_unitary_register U H hH.1 hK.1).trans hPos
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hRank' := (omitted_rank_image_eq e S (transvection_preserves_pairing t)).trans hRank
  have hC' := (omitted_card_image_eq e S).trans hC
  obtain ⟨B,J,hB,hJ,hBc,hJc,hDis,hComm',hAdj⟩ :=
    rank_eight_aligned_nine_to_seven_triple hUDP' hC' hRank' hK hKpos (A.image e)
      (omitted_image_sub e hA) ((card_image_of_injective _ e.injective).trans hAc) hD hId'
  exact seven_triple_no_one_positive hUDP' hC' hRank' hId' hK hKpos B J hB hJ hBc hJc hDis hComm' hAdj

private noncomputable def graphLabels {S : Set (PauliLabel 4)} (A : Set (omittedLabels S)) :
    Finset (PauliLabel 4) := A.toFinite.toFinset.map (Function.Embedding.subtype _)

private theorem graphLabels_mem {S : Set (PauliLabel 4)} (A : Set (omittedLabels S))
    {p : PauliLabel 4} : p ∈ graphLabels A ↔ ∃ q ∈ A, (q : PauliLabel 4) = p := by
  simp [graphLabels]

private theorem graphLabels_card {S : Set (PauliLabel 4)} (A : Set (omittedLabels S)) :
    (graphLabels A).card = A.ncard := by
  rw [graphLabels,Finset.card_map,Set.ncard_eq_toFinset_card _ A.toFinite]

private theorem graphLabels_sub {S : Set (PauliLabel 4)} (A : Set (omittedLabels S)) :
    graphLabels A ⊆ omittedLabels S := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := (graphLabels_mem A).mp hp
  exact q.property

/-- At thirteen omissions, a four-qubit Pauli family retaining the identity
and separating pure states from each other but not all states cannot have
omitted commutation rank eight. -/
theorem four_qubit_exactly_thirteen_not_rank_eight {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hC : (omittedLabels S).card = 13) (hId : (0 : PauliLabel 4) ∈ S) :
    (omittedCommutationMatrix S).rank ≠ 8 := by
  classical
  intro hRank
  obtain ⟨H,hH,hPos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  rcases rank_eight_omission_graph_patterns hUDP hbad hRank hC hId with
    ⟨A,hAc,hComm⟩ | ⟨A,J,hAc,hJc,hDis,hComm,hAdj⟩
  · apply nine_commuting_no_one_positive hUDP hC hRank hId hH hPos
      (graphLabels A) (graphLabels_sub A) ((graphLabels_card A).trans hAc)
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := (graphLabels_mem A).mp ha
    obtain ⟨q,hq,rfl⟩ := (graphLabels_mem A).mp hb
    exact hComm p hp q hq
  · apply seven_triple_no_one_positive hUDP hC hRank hId hH hPos (graphLabels A) (graphLabels J)
      (graphLabels_sub A) (graphLabels_sub J) ((graphLabels_card A).trans hAc) ((graphLabels_card J).trans hJc)
    · rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨a,ha,he⟩ := (graphLabels_mem A).mp hp
      obtain ⟨b,hb,he'⟩ := (graphLabels_mem J).mp hq
      have h : a = b := Subtype.ext (he.trans he'.symm)
      exact (Set.disjoint_left.mp hDis) ha (h.symm ▸ hb)
    · intro a ha b hb
      obtain ⟨p,hp,rfl⟩ := (graphLabels_mem A).mp ha
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨q,hq,rfl⟩ := (graphLabels_mem A).mp hb
        exact hComm p hp q (Or.inl hq)
      · obtain ⟨q,hq,rfl⟩ := (graphLabels_mem J).mp hb
        exact hComm p hp q (Or.inr hq)
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := (graphLabels_mem J).mp ha
      obtain ⟨q,hq,hpq⟩ := hAdj p hp
      exact ⟨q,(graphLabels_mem J).mpr ⟨q,hq,rfl⟩,hpq⟩

/-- At thirteen omissions, a four-qubit UDP/UDA separation has omitted
commutation rank four or six. The identity is automatically retained. -/
theorem four_qubit_exactly_thirteen_rank_four_or_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hC : (omittedLabels S).card = 13) :
    (omittedCommutationMatrix S).rank = 4 ∨ (omittedCommutationMatrix S).rank = 6 := by
  have h0 := identity_retained_at_thirteen hUDP hbad hC
  have h8 := four_qubit_exactly_thirteen_not_rank_eight hUDP hbad hC h0
  rcases (four_qubit_exactly_thirteen_rank_possibilities hUDP hbad hC).1 with ⟨h | h,_⟩ | h
  · exact Or.inl h
  · exact (h8 h).elim
  · exact Or.inr h

end PauliTomography

#print axioms PauliTomography.four_qubit_exactly_thirteen_not_rank_eight
#print axioms PauliTomography.four_qubit_exactly_thirteen_rank_four_or_six
