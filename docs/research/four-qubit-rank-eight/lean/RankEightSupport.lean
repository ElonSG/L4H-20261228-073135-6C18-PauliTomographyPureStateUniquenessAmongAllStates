import RankEightGraph
import FourQubitThirteenOmissionBoundary
import SingleActiveClifford
import ThirteenOmissionRank

open Matrix Finset Unitary

set_option maxRecDepth 1024

namespace PauliTomography

/-- A rank-eight omitted commutation matrix spans the full binary space. -/
theorem rank_eight_omitted_span_top {S : Set (PauliLabel 4)}
    (h : (omittedCommutationMatrix S).rank = 8) : omittedBinarySpan S = ⊤ := by
  let W := omittedBinarySpan S
  let E := binaryEvaluation (fun p : omittedLabels S => frozenBinaryEquiv 4 p.val)
  let L := E.comp W.subtype
  have hRank : Module.finrank (ZMod 2) (LinearMap.range L) = 8 :=
    (omitted_rank_eq_evaluation_rank S).symm.trans h
  have hd := L.finrank_range_add_finrank_ker
  rw [hRank] at hd
  apply Submodule.eq_top_of_finrank_eq
  rw [binary_finrank]
  have hW := Submodule.finrank_le W
  rw [binary_finrank] at hW
  change Module.finrank (ZMod 2) W = 8
  omega

private theorem span_top_pairing_eq {S : Set (PauliLabel 4)}
    (hTop : omittedBinarySpan S = ⊤) (a b : BinaryPauli 4)
    (h : ∀ p : omittedLabels S, frozenBinaryPairing a (frozenBinaryEquiv 4 p.val) =
      frozenBinaryPairing b (frozenBinaryEquiv 4 p.val)) : a = b := by
  let L := binaryPairingLinear a - binaryPairingLinear b
  have hS : omittedBinarySpan S ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact sub_eq_zero.mpr (h p)
  by_contra hn
  obtain ⟨x,hx⟩ := frozenBinaryPairing_nondegenerate (a-b) (sub_ne_zero.mpr hn)
  have hmem : x ∈ omittedBinarySpan S := hTop.symm ▸ Submodule.mem_top
  have hk : L x = 0 := hS hmem
  change frozenBinaryPairing a x - frozenBinaryPairing b x = 0 at hk
  rw [sub_eq_add_neg,frozenBinaryPairing_add_left,
    show frozenBinaryPairing (-b) x = -frozenBinaryPairing b x by
      rw [frozenBinaryPairing_symm (-b),show frozenBinaryPairing x (-b) = -frozenBinaryPairing x b
        from map_neg (binaryPairingLinear x) b,frozenBinaryPairing_symm x b],
    ← sub_eq_add_neg,hk] at hx
  exact zero_ne_one hx

private def omittedAnticommutationGraph (S : Set (PauliLabel 4)) :
    SimpleGraph (omittedLabels S) where
  Adj p q := commutationPairing p.val q.val ≠ 0
  symm := ⟨fun p q h => by rwa [commutationPairing_symm]⟩
  loopless := ⟨fun p h => h (commutationPairing_diag p.val)⟩

/-- The rank-eight Pauli support admits the two graph patterns with distinct rows. -/
theorem rank_eight_omission_graph_patterns {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hRank : (omittedCommutationMatrix S).rank = 8) (hCard : (omittedLabels S).card = 13)
    (hI : (0 : PauliLabel 4) ∈ S) :
    (∃ A : Set (omittedLabels S), A.ncard = 9 ∧
      ∀ a ∈ A, ∀ b ∈ A, commutationPairing a.val b.val = 0) ∨
    (∃ A J : Set (omittedLabels S), A.ncard = 7 ∧ J.ncard = 3 ∧ Disjoint A J ∧
      (∀ a ∈ A, ∀ b ∈ A ∪ J, commutationPairing a.val b.val = 0) ∧
      (∀ a ∈ J, ∃ b ∈ J, commutationPairing a.val b.val ≠ 0)) := by
  classical
  let G := omittedAnticommutationGraph S
  have hTop := rank_eight_omitted_span_top hRank
  have h5 : ¬ ∃ f : Fin 5 × Bool ↪ omittedLabels S, ∀ i, G.Adj (f (i,false)) (f (i,true)) := by
    rintro ⟨f,hf⟩
    exact (four_qubit_exactly_thirteen_rank_possibilities hUDP hbad hCard).2
      ⟨f.trans (Function.Embedding.subtype _),fun i => mem_omittedLabels.mp (f i).property,hf⟩
  have hRows (a b : omittedLabels S) (h : ∀ v, G.Adj a v ↔ G.Adj b v) : a = b := by
    apply Subtype.ext
    apply (frozenBinaryEquiv 4).injective
    apply span_top_pairing_eq hTop (frozenBinaryEquiv 4 a.val) (frozenBinaryEquiv 4 b.val)
    intro p
    have he := h p
    change commutationPairing a.val p.val ≠ 0 ↔ commutationPairing b.val p.val ≠ 0 at he
    rw [commutationPairing_eq_binary,commutationPairing_eq_binary] at he
    exact (show ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y by decide) _ _ he
  have hNon (a : omittedLabels S) : ∃ p, G.Adj a p := by
    by_contra! h
    have he := span_top_pairing_eq hTop (frozenBinaryEquiv 4 a.val) 0 (fun p => by
      rw [frozenBinaryPairing_zero_left,← commutationPairing_eq_binary]
      exact not_not.mp (h p))
    have h0 : a.val = 0 := (frozenBinaryEquiv 4).injective he
    exact (mem_omittedLabels.mp a.property) (h0.symm ▸ hI)
  have h := matching_four_distinct_row_patterns G ((Fintype.card_coe _).trans hCard) h5 hRows hNon
  rcases h with ⟨A,hA,hA0⟩ | ⟨A,J,hA,hJ,hDis,hA0,hJ1⟩
  · exact Or.inl ⟨A,hA,fun a ha b hb => not_not.mp (hA0 a ha b hb)⟩
  · exact Or.inr ⟨A,J,hA,hJ,hDis,fun a ha b hb => not_not.mp (hA0 a ha b hb),hJ1⟩

/-- At the minimum possible omission count, every omitted coefficient
of a one-positive separating witness is nonzero. -/
theorem all_thirteen_kernel_coordinates_nonzero {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 13)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (hP : positiveCount hH.1 = 1) (q : PauliLabel 4) (hq : q ∈ omittedLabels S) :
    observableCoordinate H q ≠ 0 := by
  classical
  intro hz
  let S' := insert q S
  have hU : pauliUDP S' := by
    intro ρ σ hρ hσ he
    exact hUDP ρ σ hρ hσ (fun p hp => he p (Set.mem_insert_of_mem _ hp))
  have hK : InMeasurementKernel S' H := by
    refine ⟨hH.1,hH.2.1,fun p hp => ?_⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · unfold observableCoordinate at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    · exact hH.2.2 p hp
  have hn : H ≠ 0 := by
    intro h
    have he := hH.1.eigenvalues_eq_zero_iff.mpr h
    have hc : positiveCount hH.1 = 0 := by
      unfold positiveCount
      exact Fintype.card_eq_zero_iff.mpr ⟨fun i => lt_irrefl (0 : ℝ)
        (by simpa only [congrFun he i.val,Pi.zero_apply] using i.property)⟩
    omega
  have hbad : ¬ pauliUDA S' := by
    intro hb
    have h := ((pauliUDA_iff_inertia S').mp hb H hK hn).1
    have ph : positiveCount hK.1 = positiveCount hH.1 := rfl
    omega
  have hLower := four_qubit_udp_not_uda_support_ge_thirteen hU hbad
  have hEq : omittedLabels S' = (omittedLabels S).erase q := by
    ext p
    simp [mem_omittedLabels,S',ne_comm]
  rw [hEq,Finset.card_erase_of_mem hq,hCard] at hLower
  omega

end PauliTomography

#print axioms PauliTomography.rank_eight_omission_graph_patterns
#print axioms PauliTomography.all_thirteen_kernel_coordinates_nonzero
