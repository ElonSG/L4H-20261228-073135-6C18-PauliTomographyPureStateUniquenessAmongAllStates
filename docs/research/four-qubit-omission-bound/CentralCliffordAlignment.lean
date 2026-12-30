import FourQubitNormalFormTransport
import PauliTransvectionChain
import BinarySymplecticAlign

open Matrix Finset Unitary

namespace PauliTomography

private def centralCoordinate (i : Fin 2) : BinaryPauli 4 :=
  Pi.single (Fin.natAdd 2 i) (0,1)

private theorem pairing_to_central_coordinate (p : BinaryPauli 4) (i : Fin 2) :
    frozenBinaryPairing p (centralCoordinate i) = (p (Fin.natAdd 2 i)).1 := by
  classical
  unfold frozenBinaryPairing centralCoordinate
  rw [Finset.sum_eq_single (Fin.natAdd 2 i)]
  · rw [Pi.single_eq_same]
    simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

private theorem label_is_central_of_pairing (p : PauliLabel 4)
    (h : ∀ i, frozenBinaryPairing (frozenBinaryEquiv 4 p) (centralCoordinate i) = 0) :
    ∃ C, physicalFibreLabel C = p := by
  let a : PauliLabel 2 := fun i => p (Fin.castAdd 2 i)
  let w : CentralTwo := fun i => (frozenBinaryEquiv 4 p (Fin.natAdd 2 i)).2
  obtain ⟨x,hx⟩ := activePauliLabel_bijective.2 a
  refine ⟨(x,w), ?_⟩
  unfold physicalFibreLabel
  change activeCentralLabel (activePauliLabel x) w = p
  rw [hx]
  funext j
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
  · intro i
    exact Fin.append_left _ _ _
  · intro i
    change Fin.append a (fun i => if w i = 0 then (0 : Fin 4) else 3) (Fin.natAdd 2 i) = _
    rw [Fin.append_right]
    have hlocal : ∀ k : Fin 4, (letterBinary k).1 = 0 →
        (if (letterBinary k).2 = 0 then (0 : Fin 4) else 3) = k := by decide
    have hc := h i
    rw [pairing_to_central_coordinate] at hc
    exact hlocal _ hc

theorem frozen_transvection_chain_in_binary {n : ℕ} (t : List (BinaryPauli n)) (q : PauliLabel n) :
    frozenBinaryEquiv n (frozenTransvectionChain (t.map (frozenBinaryEquiv n).symm) q) =
      binaryTransvectionChain t (frozenBinaryEquiv n q) := by
  induction t generalizing q with
  | nil => rfl
  | cons d t ih =>
    simp only [List.map_cons, frozenTransvectionChain, Equiv.trans_apply,
      binaryTransvectionChain, Function.comp_apply]
    rw [ih, frozenTransvectionEquiv_binary, Equiv.apply_symm_apply]

/-- If two independent binary labels commute with every omission, a
verified signed Clifford action sends all omissions into the fixed
two-active, two-central physical coordinate chart. -/
theorem exists_central_clifford_alignment {S : Set (PauliLabel 4)}
    (a b : BinaryPauli 4) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hpair : frozenBinaryPairing a b = 0)
    (hcomm : ∀ q ∉ S,
      frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) =
        s q • pauliObservable (e q)) ∧
      (∀ q ∉ e '' S, ∃ c, physicalFibreLabel c = q) ∧
      (∀ p q, frozenBinaryPairing (frozenBinaryEquiv 4 (e p)) (frozenBinaryEquiv 4 (e q)) =
        frozenBinaryPairing (frozenBinaryEquiv 4 p) (frozenBinaryEquiv 4 q)) := by
  have h0 : centralCoordinate 0 ≠ 0 := by decide
  have h1 : centralCoordinate 1 ≠ 0 := by decide
  have h01 : centralCoordinate 0 ≠ centralCoordinate 1 := by decide
  have horth : frozenBinaryPairing (centralCoordinate 0) (centralCoordinate 1) = 0 := by decide
  obtain ⟨t,_,hta,htb⟩ := exists_binary_transvection_chain_map_orthogonal_pair
    a b (centralCoordinate 0) (centralCoordinate 1) ha hb hab h0 h1 h01 hpair horth
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  obtain ⟨s,hs,hU⟩ := frozenTransvectionChain_realized d
  refine ⟨pauliQuarterTurnChain d,e,s,hs,hU,?_,?_⟩
  · intro p hp
    let q := e.symm p
    have hq : q ∉ S := by
      intro h
      exact hp ⟨q,h,e.apply_symm_apply p⟩
    obtain ⟨hqa,hqb⟩ := hcomm q hq
    have heq : e q = p := e.apply_symm_apply p
    have hi : ∀ i, frozenBinaryPairing (frozenBinaryEquiv 4 p) (centralCoordinate i) = 0 := by
      intro i
      have h0 : frozenBinaryPairing (frozenBinaryEquiv 4 p) (centralCoordinate 0) = 0 := by
        rw [← heq, show frozenBinaryEquiv 4 (e q) = binaryTransvectionChain t (frozenBinaryEquiv 4 q)
          from frozen_transvection_chain_in_binary t q, ← hta, binaryTransvectionChain_preserves, hqa]
      have h1 : frozenBinaryPairing (frozenBinaryEquiv 4 p) (centralCoordinate 1) = 0 := by
        rw [← heq, show frozenBinaryEquiv 4 (e q) = binaryTransvectionChain t (frozenBinaryEquiv 4 q)
          from frozen_transvection_chain_in_binary t q, ← htb, binaryTransvectionChain_preserves, hqb]
      fin_cases i
      · exact h0
      · exact h1
    exact label_is_central_of_pairing p hi
  · intro p q
    change frozenBinaryPairing (frozenBinaryEquiv 4 (frozenTransvectionChain d p))
      (frozenBinaryEquiv 4 (frozenTransvectionChain d q)) = _
    unfold d
    rw [frozen_transvection_chain_in_binary, frozen_transvection_chain_in_binary,
      binaryTransvectionChain_preserves]

end PauliTomography

#print axioms PauliTomography.exists_central_clifford_alignment
