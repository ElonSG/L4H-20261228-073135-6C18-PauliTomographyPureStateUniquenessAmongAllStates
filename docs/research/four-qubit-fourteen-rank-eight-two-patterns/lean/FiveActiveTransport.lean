import FiveActiveBlocks
import RankEightAlign
import FourteenRankEightCommutingClass

open Finset Unitary

namespace PauliTomography
namespace FourteenFive

-- The span, orthogonality and cardinality reductions below follow
-- RankEightBoundary.lean in the rank-eight thirteen-omission bundle.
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

private theorem central_span_dimension (A : Finset (PauliLabel 4))
    (q : Fin 5 ↪ PauliLabel 4) (hAc : A.card = 6) (h0 : (0 : PauliLabel 4) ∉ A)
    (hAComm : ∀ p ∈ A, ∀ b ∈ A ∪ univ.image q, commutationPairing p b = 0)
    (hEdge : ∃ i j, commutationPairing (q i) (q j) ≠ 0) :
    Module.finrank (ZMod 2) (binarySpan A) = 3 := by
  have hIso := binary_span_isotropic A (fun p hp r hr => hAComm p hp r (mem_union_left _ hr))
  have hDim := binary_span_finrank_le_four A hIso
  have hLower := binary_span_card_lower A h0
  rw [hAc] at hLower
  have h3 : 3 ≤ Module.finrank (ZMod 2) (binarySpan A) := by
    by_contra! h
    have h2 : Module.finrank (ZMod 2) (binarySpan A) ≤ 2 := by omega
    have hBound := Nat.pow_le_pow_right (by decide : 2 > 0) h2
    omega
  have h4 : Module.finrank (ZMod 2) (binarySpan A) ≠ 4 := by
    intro h
    obtain ⟨i, j, hne⟩ := hEdge
    have hOrth : binarySpan A = (pauliBilinForm 4).orthogonal (binarySpan A) := by
      apply Submodule.eq_of_le_of_finrank_le hIso
      rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4), binary_finrank, h]
    have hj (i : Fin 5) : frozenBinaryEquiv 4 (q i) ∈ binarySpan A :=
      hOrth.symm ▸ binary_mem_orthogonal A (fun p hp =>
        hAComm p hp _ (mem_union_right _ (mem_image_of_mem q (mem_univ i))))
    apply hne
    rw [commutationPairing_eq_binary, ← pauliBilinForm_apply]
    exact (hIso (hj j)) _ (hj i)
  omega

/-- The active graph radius bound transfers to the original four-qubit
measurement family when six commuting labels span the central sector. -/
theorem fourteen_rank_eight_uda_of_six_and_five {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (A : Finset (PauliLabel 4)) (q : Fin 5 ↪ PauliLabel 4)
    (hA : A ⊆ omittedLabels S) (hQ : ∀ i, q i ∈ omittedLabels S)
    (hAc : A.card = 6) (hDis : Disjoint A (univ.image q))
    (hComm : ∀ p ∈ A, ∀ b ∈ A ∪ univ.image q, commutationPairing p b = 0)
    (edge : Fin 5 → Fin 5 → Prop)
    (hEdges : ∀ i j, commutationPairing (q i) (q j) ≠ 0 ↔ edge i j)
    (hNeighbor : ∀ i, ∃ j, edge i j) :
    pauliUDA S := by
  classical
  suffices hRound : (∀ B : Finset (Fin 5), (∀ i ∈ B, ∀ j ∈ B, ¬ edge i j) → B.card ≤ 3) →
      pauliUDA S by
    by_contra hbad
    have hSmall : ¬ ∀ B : Finset (Fin 5), (∀ i ∈ B, ∀ j ∈ B, ¬ edge i j) → B.card ≤ 3 :=
      fun h => hbad (hRound h)
    push Not at hSmall
    obtain ⟨B, hB, hBig⟩ := hSmall
    obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq (show 4 ≤ B.card by omega)
    let E := C.image q
    have hE : E ⊆ univ.image q := Finset.image_subset_image (Finset.subset_univ C)
    have hUnion : A ∪ E ⊆ omittedLabels S := by
      apply Finset.union_subset hA
      intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hE hp)
      exact hQ i
    have hUnionCard : (A ∪ E).card = 10 := by
      rw [card_union_of_disjoint (hDis.mono_right hE), hAc]
      change 6 + (C.image q).card = 10
      rw [card_image_of_injective _ q.injective, hC]
    have hUnionComm : ∀ p ∈ A ∪ E, ∀ t ∈ A ∪ E, commutationPairing p t = 0 := by
      intro p hp t ht
      have hAll (r : PauliLabel 4) (hr : r ∈ A ∪ E) : r ∈ A ∪ univ.image q :=
        Finset.union_subset_union (Finset.Subset.refl A) hE hr
      rcases mem_union.mp hp with hp | hp
      · exact hComm p hp t (hAll t ht)
      · rcases mem_union.mp ht with ht | ht
        · rw [commutationPairing_symm]
          exact hComm t ht p (hAll p (mem_union_right _ hp))
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
          obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
          exact not_not.mp (fun h => hB i (hCB hi) j (hCB hj) ((hEdges i j).mp h))
    exact hbad (BasisCube.four_qubit_uda_fourteen_rank_eight_of_ten_commuting hUDP hCard hRank
      (A ∪ E) hUnion hUnionCard hUnionComm)
  intro hSmall
  by_contra hbad
  have h0 : (0 : PauliLabel 4) ∉ A := fun h =>
    (mem_omittedLabels.mp (hA h)) (identity_retained_at_fourteen hUDP hbad hCard)
  have hIso := binary_span_isotropic A (fun p hp r hr => hComm p hp r (mem_union_left _ hr))
  obtain ⟨j, hj⟩ := hNeighbor 0
  have hDim := central_span_dimension A q hAc h0 hComm ⟨0, j, (hEdges 0 j).mpr hj⟩
  obtain ⟨t, _, hFirst, hAxes⟩ := align_dimension_three_isotropic_tail_with_axes hDim hIso
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  let U := pauliQuarterTurnChain d
  obtain ⟨s, hs, hU⟩ := frozenTransvectionChain_realized d
  obtain ⟨H, hH, hPos, _⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hK : InMeasurementKernel (e '' S) K :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hKPos := (positiveCount_unitary_register U H hH.1 hK.1).trans hPos
  have he (p : PauliLabel 4) : frozenBinaryEquiv 4 (e p) =
      binaryTransvectionChain t (frozenBinaryEquiv 4 p) := frozen_transvection_chain_in_binary t p
  have hPreserves (p r : PauliLabel 4) : commutationPairing (e p) (e r) = commutationPairing p r := by
    rw [commutationPairing_eq_binary, he, he, binaryTransvectionChain_preserves,
      ← commutationPairing_eq_binary]
  let C := A.image e
  let r := q.trans e.toEmbedding
  have hSub (p : PauliLabel 4) (hp : p ∈ omittedLabels S) : e p ∈ omittedLabels (e '' S) := by
    apply mem_omittedLabels.mpr
    rintro ⟨a, ha, hr⟩
    exact (mem_omittedLabels.mp hp) (e.injective hr ▸ ha)
  have hC : C ⊆ omittedLabels (e '' S) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hSub a (hA ha)
  have hR (i : Fin 5) : r i ∈ omittedLabels (e '' S) := hSub (q i) (hQ i)
  have hImage : (univ.image q).image e = univ.image r := by
    rw [Finset.image_image]
    rfl
  have hDis' : Disjoint C (univ.image r) := by
    rw [← hImage, Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, hab⟩ := mem_image.mp hq
    exact (Finset.disjoint_left.mp hDis) ha ((e.injective hab) ▸ hb)
  have hFirst' (p : PauliLabel 4) (hp : p ∈ C) : p 0 = 0 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    apply letterBinary.injective
    change frozenBinaryEquiv 4 (e a) 0 = 0
    rw [he]
    exact hFirst _ (binary_mem_span A ha)
  have hTail' (p : PauliLabel 4) (hp : p ∈ C ∪ univ.image r) (i : Fin 3) :
      pauliFlip p i.succ = 0 := by
    change p ∈ A.image e ∪ univ.image r at hp
    rw [← hImage, ← Finset.image_union] at hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    have hOrth := binary_mem_orthogonal A (fun a ha => hComm a ha b hb)
    obtain ⟨x, hx, hx'⟩ := hAxes i
    have hBX : frozenBinaryPairing (frozenBinaryEquiv 4 b) x = 0 := by
      rw [frozenBinaryPairing_symm, ← pauliBilinForm_apply]
      exact hOrth x hx
    change (frozenBinaryEquiv 4 (e b) i.succ).1 = 0
    rw [← rankEightZ_pairing, he, ← hx', binaryTransvectionChain_preserves]
    exact hBX
  have hEdges' (i j : Fin 5) : commutationPairing (r i) (r j) ≠ 0 ↔ edge i j := by
    change commutationPairing (e (q i)) (e (q j)) ≠ 0 ↔ _
    rw [hPreserves]
    exact hEdges i j
  exact aligned_five_not_one_positive
    ((pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP)
    ((omitted_card_image_eq e S).trans hCard)
    ((omitted_rank_image_eq e S hPreserves).trans hRank) hK C r hC hR
    ((Finset.card_image_of_injective _ e.injective).trans hAc) hDis' hFirst' hTail'
    edge hEdges' hNeighbor hSmall hKPos

end FourteenFive
end PauliTomography

#print axioms PauliTomography.FourteenFive.fourteen_rank_eight_uda_of_six_and_five
