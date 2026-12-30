import RankSixOrbitCheckedCoverage
import FourteenSymplecticGraphPatterns
import RankEightSupport

open Finset Matrix

namespace PauliTomography

private theorem omitted_insert_eq_erase {n : ℕ} (S : Set (PauliLabel n))
    (q : PauliLabel n) : omittedLabels (insert q S) = (omittedLabels S).erase q := by
  classical
  ext p
  simp [mem_omittedLabels, ne_comm]

private theorem udp_insert {n : ℕ} {S : Set (PauliLabel n)}
    (h : pauliUDP S) (q : PauliLabel n) : pauliUDP (insert q S) := by
  intro ρ σ hρ hσ hd
  exact h ρ σ hρ hσ (fun p hp => hd p (Set.mem_insert_of_mem q hp))

theorem identity_retained_at_fourteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card = 14) :
    (0 : PauliLabel 4) ∈ S := by
  classical
  by_contra hI
  have hcount : (omittedLabels (insert (0 : PauliLabel 4) S)).card ≤ 13 := by
    rw [omitted_insert_eq_erase, Finset.card_erase_of_mem (mem_omittedLabels.mpr hI), hcard]
  have hNew := four_qubit_uda_of_udp_at_most_thirteen (udp_insert hUDP 0) hcount
  apply hbad
  intro ρ σ hρ hσ hData
  apply hNew ρ σ hρ hσ
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · rw [show pauliObservable (0 : PauliLabel 4) = 1 from pauliObservable_identity,
      Matrix.one_mul, Matrix.one_mul, hρ.1.2, hσ.2]
  · exact hData p hp

theorem all_fourteen_kernel_coordinates_nonzero {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 14)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (hP : positiveCount hH.1 = 1) (q : PauliLabel 4) (hq : q ∈ omittedLabels S) :
    observableCoordinate H q ≠ 0 := by
  classical
  intro hz
  have hcount : (omittedLabels (insert q S)).card ≤ 13 := by
    rw [omitted_insert_eq_erase, Finset.card_erase_of_mem hq, hcard]
  have hK : InMeasurementKernel (insert q S) H := by
    refine ⟨hH.1, hH.2.1, fun p hp => ?_⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · unfold observableCoordinate at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    · exact hH.2.2 p hp
  have hn : H ≠ 0 := by
    intro hzH
    have he := hH.1.eigenvalues_eq_zero_iff.mpr hzH
    have hc : positiveCount hH.1 = 0 := by
      unfold positiveCount
      exact Fintype.card_eq_zero_iff.mpr ⟨fun i => lt_irrefl (0 : ℝ)
        (by simpa only [congrFun he i.val, Pi.zero_apply] using i.property)⟩
    omega
  have hNew := four_qubit_uda_of_udp_at_most_thirteen (udp_insert hUDP q) hcount
  have hb := ((pauliUDA_iff_inertia (insert q S)).mp hNew H hK hn).1
  change 2 ≤ positiveCount hH.1 at hb
  omega

theorem four_qubit_omissions_ge_nine_add_matching {S : Set (PauliLabel 4)} {k : ℕ}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S)
    (f : Fin k × Bool ↪ PauliLabel 4) (hf : ∀ u, f u ∉ S)
    (hp : ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    9 + k ≤ (omittedLabels S).card := by
  obtain ⟨H, hH, hpos, hR, hform⟩ := exists_omitted_kernel_of_udp_not_uda hUDP hbad
  have h := matched_support_gt_half_dimension (omittedLabels S)
    (fun p => (observableCoordinate H p).re) hH.1 hform hH.2.1 hpos hR k f
    (fun u => mem_omittedLabels.mpr (hf u))
    (fun i => observables_anticommute_of_nonzero_pairing _ _ (hp i))
  norm_num at h
  have h' : (8 : ℝ) + k < (omittedLabels S).card := by linarith
  have hnat : 8 + k < (omittedLabels S).card := by exact_mod_cast h'
  omega

theorem four_qubit_no_six_pairs_at_most_fourteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card ≤ 14) :
    ¬ ∃ f : Fin 6 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  rintro ⟨f, hf, hp⟩
  have h := four_qubit_omissions_ge_nine_add_matching hUDP hbad f hf hp
  omega

def fourteenOmissionGraph (S : Set (PauliLabel 4)) : SimpleGraph (omittedLabels S) where
  Adj p q := commutationPairing p.val q.val ≠ 0
  symm := ⟨fun p q h => by rwa [commutationPairing_symm]⟩
  loopless := ⟨fun p h => h (commutationPairing_diag p.val)⟩

private theorem pairing_eq_of_full_omitted_span {S : Set (PauliLabel 4)}
    (hTop : omittedBinarySpan S = ⊤) (a b : BinaryPauli 4)
    (h : ∀ p : omittedLabels S, frozenBinaryPairing a (frozenBinaryEquiv 4 p.val) =
      frozenBinaryPairing b (frozenBinaryEquiv 4 p.val)) : a = b := by
  let L := binaryPairingLinear a - binaryPairingLinear b
  have hS : omittedBinarySpan S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact sub_eq_zero.mpr (h p)
  by_contra hn
  obtain ⟨x, hx⟩ := frozenBinaryPairing_nondegenerate (a - b) (sub_ne_zero.mpr hn)
  have hxSpan : x ∈ omittedBinarySpan S := hTop.symm ▸ Submodule.mem_top
  have hk := hS hxSpan
  change frozenBinaryPairing a x - frozenBinaryPairing b x = 0 at hk
  rw [sub_eq_add_neg, frozenBinaryPairing_add_left,
    show frozenBinaryPairing (-b) x = -frozenBinaryPairing b x by
      rw [frozenBinaryPairing_symm (-b), show frozenBinaryPairing x (-b) = -frozenBinaryPairing x b
        from map_neg (binaryPairingLinear x) b, frozenBinaryPairing_symm x b],
    ← sub_eq_add_neg, hk] at hx
  exact zero_ne_one hx

/-- Five possible component-size patterns for a fourteen-omission
four-qubit separation whose omitted commutation matrix has rank eight. -/
theorem four_qubit_rank_eight_fourteen_graph_patterns {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8) :
    ∃ D : Set (omittedLabels S),
      let R := (fourteenOmissionGraph S).induce Dᶜ
      (D.ncard, (singletonComponents R).ncard, (nonsingletonComponents R).ncard,
        (oddNonsingletonComponents R).ncard) ∈
        ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(4,10,0,0),(5,9,0,0)] :
          List (ℕ × ℕ × ℕ × ℕ)) := by
  classical
  let G := fourteenOmissionGraph S
  let f : omittedLabels S ↪ BinaryPauli 4 :=
    (Function.Embedding.subtype _).trans (frozenBinaryEquiv 4).toEmbedding
  have h0 (x : omittedLabels S) : f x ≠ 0 := by
    intro he
    have hz : x.val = 0 := (frozenBinaryEquiv 4).injective he
    exact (mem_omittedLabels.mp x.property) (hz.symm ▸ identity_retained_at_fourteen hUDP hbad hcard)
  have hAdj (x y : omittedLabels S) : G.Adj x y ↔ pauliBilinForm 4 (f x) (f y) ≠ 0 := by
    change commutationPairing x.val y.val ≠ 0 ↔ pauliBilinForm 4 (f x) (f y) ≠ 0
    rw [commutationPairing_eq_binary, pauliBilinForm_apply]
    rfl
  have hTop := rank_eight_omitted_span_top hRank
  have hRows (x y : omittedLabels S) (h : ∀ z, G.Adj x z ↔ G.Adj y z) : x = y := by
    apply f.injective
    apply pairing_eq_of_full_omitted_span hTop
    intro z
    have h' := (hAdj x z).symm.trans ((h z).trans (hAdj y z))
    exact (show ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) _ _ h'
  have hNon (x : omittedLabels S) : ∃ z, G.Adj x z := by
    by_contra! h
    apply h0 x
    apply pairing_eq_of_full_omitted_span hTop
    intro z
    rw [frozenBinaryPairing_zero_left]
    exact not_not.mp (fun hne => h z ((hAdj x z).mpr hne))
  have hNo : ¬∃ g : Fin 6 × Bool ↪ omittedLabels S, ∀ i, G.Adj (g (i,false)) (g (i,true)) := by
    rintro ⟨g, hg⟩
    exact four_qubit_no_six_pairs_at_most_fourteen hUDP hbad hcard.le
      ⟨g.trans (Function.Embedding.subtype _), fun u => mem_omittedLabels.mp (g u).property, hg⟩
  exact fourteen_symplectic_graph_patterns G ((Fintype.card_coe _).trans hcard)
    (pauliBilinForm 4) (pauliBilinForm_nondegenerate 4)
    ⟨fun x y => frozenBinaryPairing_symm x y⟩ (fun x => frozenBinaryPairing_diag x)
    (by rw [binary_finrank]) f h0 hAdj hRows hNon hNo

end PauliTomography

#print axioms PauliTomography.identity_retained_at_fourteen
#print axioms PauliTomography.all_fourteen_kernel_coordinates_nonzero
#print axioms PauliTomography.four_qubit_omissions_ge_nine_add_matching
#print axioms PauliTomography.four_qubit_rank_eight_fourteen_graph_patterns
