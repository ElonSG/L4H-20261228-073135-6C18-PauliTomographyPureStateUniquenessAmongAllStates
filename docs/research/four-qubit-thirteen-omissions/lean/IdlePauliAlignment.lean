import CentralTriple
import PauliMeasurementTransport

open Matrix Finset Unitary

namespace PauliTomography

def idlePauliLabel (p : PauliLabel 3) : PauliLabel 4 := Fin.append p (0 : PauliLabel 1)

private def unitAtLastX : BinaryPauli 4 := Pi.single 3 (1,0)
private def unitAtLastZ : BinaryPauli 4 := Pi.single 3 (0,1)

private theorem pairing_lastX (p : BinaryPauli 4) :
    frozenBinaryPairing p unitAtLastX = (p 3).2 := by
  classical
  unfold frozenBinaryPairing unitAtLastX
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · rw [Pi.single_eq_same]
    simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

private theorem pairing_lastZ (p : BinaryPauli 4) :
    frozenBinaryPairing p unitAtLastZ = (p 3).1 := by
  classical
  unfold frozenBinaryPairing unitAtLastZ
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · rw [Pi.single_eq_same]
    simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

private theorem idlePauliLabel_of_zero_last (q : PauliLabel 4) (hq : q 3 = 0) :
    ∃ p, idlePauliLabel p = q := by
  let p : PauliLabel 3 := fun i => q (Fin.castAdd 1 i)
  refine ⟨p,?_⟩
  funext i
  refine Fin.addCases (m := 3) (n := 1) ?_ ?_ i
  · intro a
    exact Fin.append_left _ _ _
  · intro a
    change Fin.append p (0 : PauliLabel 1) (Fin.natAdd 3 a) = _
    rw [Fin.append_right]
    have ha : Fin.natAdd 3 a = 3 := by fin_cases a; rfl
    rw [ha]
    exact hq.symm

/-- A rank-six omitted pairing can have only binary span dimension six
or seven in the four-qubit register. -/
theorem rank_six_span_six_or_seven (S : Set (PauliLabel 4))
    (hRank : (omittedCommutationMatrix S).rank = 6) :
    Module.finrank (ZMod 2) (omittedBinarySpan S) = 6 ∨
      Module.finrank (ZMod 2) (omittedBinarySpan S) = 7 := by
  let W := omittedBinarySpan S
  let V := (pauliBilinForm 4).orthogonal W
  let E := binaryEvaluation (fun p : omittedLabels S => frozenBinaryEquiv 4 p.val)
  let L := E.comp W.subtype
  have hr : Module.finrank (ZMod 2) (LinearMap.range L) = 6 :=
    (omitted_rank_eq_evaluation_rank S).symm.trans hRank
  have hdim := L.finrank_range_add_finrank_ker
  change Module.finrank (ZMod 2) (LinearMap.range L) +
    Module.finrank (ZMod 2) (LinearMap.ker L) = Module.finrank (ZMod 2) W at hdim
  have hV : Module.finrank (ZMod 2) V = 8 - Module.finrank (ZMod 2) W := by
    unfold V
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4),binary_finrank]
  have h := omitted_rank_add_orthogonal_ge_span S
  change Module.finrank (ZMod 2) W ≤ (omittedCommutationMatrix S).rank + Module.finrank (ZMod 2) V at h
  change Module.finrank (ZMod 2) W = 6 ∨ Module.finrank (ZMod 2) W = 7
  omega

/-- When the commutation rank and the span dimension are both six, the
ambient orthogonal space contains an anticommuting pair. -/
theorem exists_idle_pair_of_rank_six_span_six (S : Set (PauliLabel 4))
    (hRank : (omittedCommutationMatrix S).rank = 6)
    (hSpan : Module.finrank (ZMod 2) (omittedBinarySpan S) = 6) :
    ∃ a b : BinaryPauli 4, frozenBinaryPairing a b = 1 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0 := by
  classical
  let W := omittedBinarySpan S
  let V := (pauliBilinForm 4).orthogonal W
  let E := binaryEvaluation (fun p : omittedLabels S => frozenBinaryEquiv 4 p.val)
  let L := E.comp W.subtype
  have hperfect : Module.finrank (ZMod 2) (LinearMap.range L) = 6 :=
    (omitted_rank_eq_evaluation_rank S).symm.trans hRank
  have hker : LinearMap.ker L = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hdim := L.finrank_range_add_finrank_ker
    change Module.finrank (ZMod 2) W = 6 at hSpan
    omega
  have hWV {x : BinaryPauli 4} (hx : x ∈ W) (hy : x ∈ V) : x = 0 := by
    have h : (⟨x,hx⟩ : W) ∈ LinearMap.ker L := by
      apply LinearMap.mem_ker.mpr
      funext p
      exact hy (frozenBinaryEquiv 4 p.val) (Submodule.subset_span ⟨p,rfl⟩)
    rw [hker] at h
    have hz : (⟨x,hx⟩ : W) = 0 := by simpa using h
    exact congrArg Subtype.val hz
  have hdim : Module.finrank (ZMod 2) V = 2 := by
    unfold V
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4),binary_finrank]
    exact congrArg (8 - ·) hSpan
  have hRefl : (pauliBilinForm 4).IsRefl := by
    intro a b h
    change frozenBinaryPairing a b = 0 at h
    rw [pauliBilinForm_apply,frozenBinaryPairing_symm]
    exact h
  have hdouble : (pauliBilinForm 4).orthogonal V = W :=
    LinearMap.BilinForm.orthogonal_orthogonal (pauliBilinForm_nondegenerate 4) hRefl W
  let B := Module.finBasis (ZMod 2) ↥V
  let i : Fin (Module.finrank (ZMod 2) V) := ⟨0,by omega⟩
  let a : BinaryPauli 4 := (B i).val
  have ha : a ≠ 0 := fun h => B.ne_zero i (Subtype.ext h)
  obtain ⟨b,hb,hpair⟩ : ∃ b ∈ V, frozenBinaryPairing a b = 1 := by
    by_contra! h
    have haO : a ∈ (pauliBilinForm 4).orthogonal V := by
      intro b hb
      rw [pauliBilinForm_apply,frozenBinaryPairing_symm]
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact (hcases _).resolve_right (h b hb)
    rw [hdouble] at haO
    exact ha (hWV haO (B i).property)
  refine ⟨a,b,hpair,?_⟩
  intro q hq
  have hqW : frozenBinaryEquiv 4 q ∈ W := Submodule.subset_span ⟨⟨q,mem_omittedLabels.mpr hq⟩,rfl⟩
  exact ⟨(B i).property _ hqW,hb _ hqW⟩

/-- Any ambient anticommuting pair centralizing every omitted label
can be put on the idle fourth qubit by a physical signed unitary. -/
theorem exists_idle_clifford_alignment {S : Set (PauliLabel 4)}
    (a b : BinaryPauli 4) (hpair : frozenBinaryPairing a b = 1)
    (hcomm : ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
      frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) = s q • pauliObservable (e q)) ∧
      ∀ q ∉ e '' S, ∃ p, idlePauliLabel p = q := by
  have hlast : frozenBinaryPairing unitAtLastX unitAtLastZ = 1 := by decide
  obtain ⟨t,_,hta,htb⟩ := exists_binary_transvection_chain_map_pair a b _ _ hpair hlast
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
  obtain ⟨hqa,hqb⟩ := hcomm q hq
  have hx : frozenBinaryPairing (frozenBinaryEquiv 4 p) unitAtLastX = 0 := by
    rw [hq',← hta,binaryTransvectionChain_preserves,hqa]
  have hz : frozenBinaryPairing (frozenBinaryEquiv 4 p) unitAtLastZ = 0 := by
    rw [hq',← htb,binaryTransvectionChain_preserves,hqb]
  rw [pairing_lastX] at hx
  rw [pairing_lastZ] at hz
  apply idlePauliLabel_of_zero_last
  have hl : ∀ p : Fin 4, letterBinary p = (0,0) → p = 0 := by decide
  exact hl (p 3) (Prod.ext hz hx)

end PauliTomography

#print axioms PauliTomography.exists_idle_pair_of_rank_six_span_six
#print axioms PauliTomography.exists_idle_clifford_alignment
