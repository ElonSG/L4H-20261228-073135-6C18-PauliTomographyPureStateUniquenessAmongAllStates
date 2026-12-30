import IdlePauliAlignment

open Matrix Finset Unitary

namespace PauliTomography

/-- Three active Pauli factors, followed by either I or Z. -/
def threeActiveCentralLabel (p : PauliLabel 3) (b : Fin 2) : PauliLabel 4 :=
  Fin.append p (fun _ : Fin 1 => if b = 0 then 0 else 3)

theorem threeActiveCentralLabel_injective : Function.Injective
    (fun x : PauliLabel 3 × Fin 2 => threeActiveCentralLabel x.1 x.2) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  apply Prod.ext
  · funext i
    simpa only [threeActiveCentralLabel,Fin.append_left] using congrFun h (Fin.castAdd 1 i)
  · have hlast := congrFun h 3
    change (if b = 0 then (0 : Fin 4) else 3) = (if c = 0 then 0 else 3) at hlast
    exact (show Function.Injective (fun v : Fin 2 => if v = 0 then (0 : Fin 4) else 3) by decide) hlast

theorem threeActiveCentralLabel_pairing (p q : PauliLabel 3) (b c : Fin 2) :
    commutationPairing (threeActiveCentralLabel p b) (threeActiveCentralLabel q c) = commutationPairing p q := by
  rw [commutationPairing_eq_binary,commutationPairing_eq_binary]
  let D (r s : Fin 4) : ZMod 2 := (letterBinary r).1 * (letterBinary s).2 + (letterBinary r).2 * (letterBinary s).1
  change (∑ i : Fin (3+1), D (threeActiveCentralLabel p b i) (threeActiveCentralLabel q c i)) =
    ∑ i : Fin 3, D (p i) (q i)
  rw [Fin.sum_univ_add]
  simp only [threeActiveCentralLabel,Fin.append_left,Fin.append_right,Fin.sum_univ_one]
  have hlast : ∀ b c : Fin 2, D (if b = 0 then 0 else 3) (if c = 0 then 0 else 3) = 0 := by decide +revert
  rw [hlast,add_zero]

private def threeCentralAxis : BinaryPauli 4 := Pi.single 3 (0,1)

private theorem pairing_three_axis (x : BinaryPauli 4) : frozenBinaryPairing x threeCentralAxis = (x 3).1 := by
  classical
  unfold frozenBinaryPairing threeCentralAxis
  rw [Finset.sum_eq_single 3]
  · rw [Pi.single_eq_same]
    simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp
  · simp

private theorem threeActiveCentralLabel_of_axis (q : PauliLabel 4)
    (hq : frozenBinaryPairing (frozenBinaryEquiv 4 q) threeCentralAxis = 0) :
    ∃ p b, threeActiveCentralLabel p b = q := by
  let p : PauliLabel 3 := fun i => q (Fin.castAdd 1 i)
  let b : Fin 2 := if q 3 = 0 then 0 else 1
  have hlast : q 3 = 0 ∨ q 3 = 3 := by
    rw [pairing_three_axis] at hq
    exact (show ∀ v : Fin 4, (letterBinary v).1 = 0 → v = 0 ∨ v = 3 by decide) (q 3) hq
  refine ⟨p,b,?_⟩
  funext i
  refine Fin.addCases (m := 3) (n := 1) ?_ ?_ i
  · intro j
    exact Fin.append_left _ _ _
  · intro j
    fin_cases j
    change (if b = 0 then (0 : Fin 4) else 3) = q 3
    rcases hlast with h | h <;> simp [b,h]

/-- Support span of dimension seven leaves a nonzero common commuting
axis. Signed physical conjugation aligns it with the fourth Z factor. -/
theorem exists_three_active_clifford_of_span_seven {S : Set (PauliLabel 4)}
    (hspan : Module.finrank (ZMod 2) (omittedBinarySpan S) = 7) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) = s q • pauliObservable (e q)) ∧
      (∀ q ∉ e '' S, ∃ p b, threeActiveCentralLabel p b = q) ∧
      ∀ p q, commutationPairing (e p) (e q) = commutationPairing p q := by
  let W := omittedBinarySpan S
  let V := (pauliBilinForm 4).orthogonal W
  have hv : Module.finrank (ZMod 2) V = 1 := by
    unfold V W
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4),binary_finrank,hspan]
  let B := Module.finBasis (ZMod 2) V
  let i : Fin (Module.finrank (ZMod 2) V) := ⟨0,by omega⟩
  let a : BinaryPauli 4 := (B i).val
  have ha : a ≠ 0 := fun h => B.ne_zero i (Subtype.ext h)
  have haxis : threeCentralAxis ≠ 0 := by decide
  obtain ⟨t,_,hta⟩ := exists_binary_transvection_chain_map a threeCentralAxis ha haxis
  let d := t.map (frozenBinaryEquiv 4).symm
  let e := frozenTransvectionChain d
  obtain ⟨s,hs,hact⟩ := frozenTransvectionChain_realized d
  have heq (q : PauliLabel 4) : frozenBinaryEquiv 4 (e q) =
      binaryTransvectionChain t (frozenBinaryEquiv 4 q) := frozen_transvection_chain_in_binary t q
  refine ⟨pauliQuarterTurnChain d,e,s,hs,hact,?_,?_⟩
  · intro p hp
    let q := e.symm p
    have he : e q = p := e.apply_symm_apply p
    have hq : q ∉ S := fun h => hp ⟨q,h,he⟩
    have hw : frozenBinaryEquiv 4 q ∈ W := Submodule.subset_span ⟨⟨q,mem_omittedLabels.mpr hq⟩,rfl⟩
    have hp' : frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 := (B i).property _ hw
    apply threeActiveCentralLabel_of_axis
    rw [← he,heq,← hta,binaryTransvectionChain_preserves,hp']
  · intro p q
    rw [commutationPairing_eq_binary,heq,heq,binaryTransvectionChain_preserves,← commutationPairing_eq_binary]

end PauliTomography

#print axioms PauliTomography.exists_three_active_clifford_of_span_seven
#print axioms PauliTomography.threeActiveCentralLabel_pairing
