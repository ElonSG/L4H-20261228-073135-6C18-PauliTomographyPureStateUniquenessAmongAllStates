import CentralTriple
import FourQubitNormalFormTransport
import SingleActiveBlocks

open Matrix Finset Unitary

namespace PauliTomography

private def bitZ (i : Fin 4) : BinaryPauli 4 := Pi.single i (0,1)

private def activeProjectionTwo (x : BinaryPauli 4) : BinaryPauli 2 :=
  fun i => x (Fin.castAdd 2 i)

private def liftActiveTwo (x : BinaryPauli 2) : BinaryPauli 4 := Fin.append x (0 : BinaryPauli 2)

private theorem pairing_bitZ (x : BinaryPauli 4) (i : Fin 4) :
    frozenBinaryPairing x (bitZ i) = (x i).1 := by
  classical
  unfold frozenBinaryPairing bitZ
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

private theorem lift_pairing (x : BinaryPauli 4) (y : BinaryPauli 2) :
    frozenBinaryPairing x (liftActiveTwo y) = frozenBinaryPairing (activeProjectionTwo x) y := by
  unfold frozenBinaryPairing
  change (∑ j : Fin (2+2), ((x j).1 * (liftActiveTwo y j).2 + (x j).2 * (liftActiveTwo y j).1)) = _
  rw [Fin.sum_univ_add]
  simp only [liftActiveTwo, Fin.append_left, Fin.append_right, activeProjectionTwo,
    Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Finset.sum_const_zero]

private theorem nontrivial_projection (x : BinaryPauli 4)
    (h2 : frozenBinaryPairing x (bitZ 2) = 0) (h3 : frozenBinaryPairing x (bitZ 3) = 0)
    (hspan : x ∉ Submodule.span (ZMod 2) ({bitZ 2, bitZ 3} : Set (BinaryPauli 4))) :
    activeProjectionTwo x ≠ 0 := by
  intro h
  apply hspan
  rw [Submodule.mem_span_pair]
  refine ⟨(x 2).2,(x 3).2,?_⟩
  funext i
  rw [pairing_bitZ] at h2 h3
  have h0 : x 0 = 0 := congrFun h 0
  have h1 : x 1 = 0 := congrFun h 1
  fin_cases i
  · simp [bitZ, h0]
  · simp [bitZ, h1]
  · apply Prod.ext <;> simp [bitZ, h2]
  · apply Prod.ext <;> simp [bitZ, h3]

/-- Three independent binary commuting directions can be aligned to
the last three physical Z factors by a chain of Pauli quarter-turns. -/
theorem exists_binary_align_central_triple (a b c : BinaryPauli 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hc : c ≠ 0) (hca : c ≠ a) (hcb : c ≠ b) (hcab : c ≠ a+b)
    (hab0 : frozenBinaryPairing a b = 0) (hac : frozenBinaryPairing a c = 0)
    (hbc : frozenBinaryPairing b c = 0) :
    ∃ t : List (BinaryPauli 4), binaryTransvectionChain t a = bitZ 2 ∧
      binaryTransvectionChain t b = bitZ 3 ∧ binaryTransvectionChain t c = bitZ 1 := by
  have hA : bitZ 2 ≠ 0 := by decide
  have hB : bitZ 3 ≠ 0 := by decide
  have hAB : bitZ 2 ≠ bitZ 3 := by decide
  have hAB0 : frozenBinaryPairing (bitZ 2) (bitZ 3) = 0 := by decide
  obtain ⟨t,_,hta,htb⟩ :=
    exists_binary_transvection_chain_map_orthogonal_pair a b _ _ ha hb hab hA hB hAB hab0 hAB0
  let u := binaryTransvectionChain t c
  have hu2 : frozenBinaryPairing u (bitZ 2) = 0 := by
    unfold u
    rw [← hta,binaryTransvectionChain_preserves,frozenBinaryPairing_symm,hac]
  have hu3 : frozenBinaryPairing u (bitZ 3) = 0 := by
    unfold u
    rw [← htb,binaryTransvectionChain_preserves,frozenBinaryPairing_symm,hbc]
  have hu : activeProjectionTwo u ≠ 0 := by
    apply nontrivial_projection u hu2 hu3
    intro h
    rw [Submodule.mem_span_pair] at h
    obtain ⟨s,t',he⟩ := h
    obtain ⟨L,hL⟩ := binaryTransvectionChain_linear t
    have hl : L (s • a + t' • b) = L c := by
      rw [map_add, map_smul, map_smul, hL, hL, hL, hta, htb]
      exact he
    have hLinj : Function.Injective L := by
      intro x y he
      rw [hL,hL] at he
      exact binaryTransvectionChain_injective t he
    have hcspan := (mem_binary_span_pair_iff a b c).mp
      (Submodule.mem_span_pair.mpr ⟨s,t',hLinj hl⟩)
    exact hcspan.elim hc (fun h => h.elim hca (fun h' => h'.elim hcb hcab))
  have hC : activeProjectionTwo (bitZ 1) ≠ 0 := by decide
  obtain ⟨w,huw,hcw⟩ :=
    frozenBinaryPairing_common_partner (activeProjectionTwo u) (activeProjectionTwo (bitZ 1)) hu hC
  let v := liftActiveTwo w
  have h1 : frozenBinaryPairing u v = 1 := by rw [lift_pairing]; exact huw
  have h2 : frozenBinaryPairing v (bitZ 1) = 1 := by rw [frozenBinaryPairing_symm,lift_pairing]; exact hcw
  have hfix (i : Fin 4)
      (hi : frozenBinaryPairing u (bitZ i) = 0 ∧
        frozenBinaryPairing v (bitZ i) = 0 ∧ frozenBinaryPairing (bitZ 1) (bitZ i) = 0) :
      binaryTransvection (v+bitZ 1) (binaryTransvection (u+v) (bitZ i)) = bitZ i := by
    have hleft : frozenBinaryPairing (u+v) (bitZ i) = 0 := by
      rw [frozenBinaryPairing_add_left,hi.1,hi.2.1,add_zero]
    have hright : frozenBinaryPairing (v+bitZ 1) (bitZ i) = 0 := by
      rw [frozenBinaryPairing_add_left,hi.2.1,hi.2.2,add_zero]
    rw [binaryTransvection_fixes hleft,binaryTransvection_fixes hright]
  refine ⟨t ++ [u+v,v+bitZ 1], ?_, ?_, ?_⟩
  · rw [binaryTransvectionChain_append, hta]
    exact hfix 2 ⟨hu2,by rw [pairing_bitZ]; rfl,by decide⟩
  · rw [binaryTransvectionChain_append, htb]
    exact hfix 3 ⟨hu3,by rw [pairing_bitZ]; rfl,by decide⟩
  · rw [binaryTransvectionChain_append]
    change binaryTransvection (v+bitZ 1) (binaryTransvection (u+v) u) = _
    rw [binaryTransvection_maps h1,binaryTransvection_maps h2]

private theorem single_active_label_of_central (q : PauliLabel 4)
    (h : ∀ i : Fin 3, (frozenBinaryEquiv 4 q (Fin.natAdd 1 i)).1 = 0) :
    ∃ p z, singleActiveCentralLabel p z = q := by
  let p : PauliLabel 1 := fun i => q (Fin.castAdd 3 i)
  let z : CentralThree := fun i => (frozenBinaryEquiv 4 q (Fin.natAdd 1 i)).2
  refine ⟨p,z,?_⟩
  funext i
  refine Fin.addCases (m := 1) (n := 3) ?_ ?_ i
  · intro a
    exact Fin.append_left _ _ _
  · intro a
    change Fin.append p (fun i => if z i = 0 then (0 : Fin 4) else 3) (Fin.natAdd 1 a) = _
    rw [Fin.append_right]
    have hlocal : ∀ k : Fin 4, (letterBinary k).1 = 0 →
        (if (letterBinary k).2 = 0 then (0 : Fin 4) else 3) = k := by decide
    exact hlocal _ (h a)

/-- For commutation rank at most two, the original omissions admit a
physical normal form with one active qubit and three central qubits. -/
theorem exists_single_active_clifford {S : Set (PauliLabel 4)}
    (hrank : (omittedCommutationMatrix S).rank ≤ 2) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) = s q • pauliObservable (e q)) ∧
      ∀ q ∉ e '' S, ∃ p z, singleActiveCentralLabel p z = q := by
  obtain ⟨a,b,c,ha,hb,hab,hc,hca,hcb,hcab,hab0,hac,hbc,hcomm⟩ := exists_central_triple_of_rank_le_two S hrank
  obtain ⟨t,hta,htb,htc⟩ := exists_binary_align_central_triple a b c ha hb hab hc hca hcb hcab hab0 hac hbc
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  obtain ⟨s,hs,hact⟩ := frozenTransvectionChain_realized d
  refine ⟨pauliQuarterTurnChain d,e,s,hs,hact,?_⟩
  intro p hp
  let q := e.symm p
  have heq : e q = p := e.apply_symm_apply p
  have hq : q ∉ S := fun h => hp ⟨q,h,heq⟩
  have hq' : frozenBinaryEquiv 4 p = binaryTransvectionChain t (frozenBinaryEquiv 4 q) := by
    rw [← heq]
    exact frozen_transvection_chain_in_binary t q
  obtain ⟨hqa,hqb,hqc⟩ := hcomm q hq
  have h1 : frozenBinaryPairing (frozenBinaryEquiv 4 p) (bitZ 1) = 0 := by
    rw [hq', ← htc, binaryTransvectionChain_preserves, hqc]
  have h2 : frozenBinaryPairing (frozenBinaryEquiv 4 p) (bitZ 2) = 0 := by
    rw [hq', ← hta, binaryTransvectionChain_preserves, hqa]
  have h3 : frozenBinaryPairing (frozenBinaryEquiv 4 p) (bitZ 3) = 0 := by
    rw [hq', ← htb, binaryTransvectionChain_preserves, hqb]
  apply single_active_label_of_central
  intro i
  fin_cases i
  · exact (pairing_bitZ _ 1).symm ▸ h1
  · exact (pairing_bitZ _ 2).symm ▸ h2
  · exact (pairing_bitZ _ 3).symm ▸ h3

end PauliTomography

#print axioms PauliTomography.exists_binary_align_central_triple
#print axioms PauliTomography.exists_single_active_clifford
