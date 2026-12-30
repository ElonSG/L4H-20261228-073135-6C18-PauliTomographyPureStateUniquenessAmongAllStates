import AffineFourBlockInertia
import ThreeActiveFrequencyAggregate

open Matrix Finset Unitary

namespace PauliTomography

private def omittedWords : List (PauliLabel 4) :=
  [![0,0,0,3], ![1,0,0,0], ![1,0,0,3], ![3,0,0,0], ![3,0,0,3],
   ![0,1,0,0], ![0,1,0,3], ![1,1,0,0], ![1,1,0,3], ![0,3,0,0],
   ![1,0,1,0], ![1,0,1,3], ![3,0,3,0]]

/-- The first residual mask after the frequency and split-plane tests. -/
def affineThirteen : Set (PauliLabel 4) := fun p => p ∉ omittedWords

theorem affine_thirteen_card : (omittedLabels affineThirteen).card = 13 := by
  classical
  have heq : omittedLabels affineThirteen = omittedWords.toFinset := by
    ext q
    rw [mem_omittedLabels, List.mem_toFinset]
    exact not_not
  rw [heq]
  decide

private def turns : List (PauliLabel 4) := [![0,2,0,0], ![0,0,2,0]]

private def rotatedWords : List (PauliLabel 4) :=
  [![0,0,0,3], ![1,0,0,0], ![1,0,0,3], ![3,0,0,0], ![3,0,0,3],
   ![0,3,0,0], ![0,3,0,3], ![1,3,0,0], ![1,3,0,3], ![0,1,0,0],
   ![1,0,3,0], ![1,0,3,3], ![3,0,1,0]]

private theorem rotatedWords_eq :
    omittedWords.map (frozenTransvectionChain turns) = rotatedWords := by decide

private def rotatedSet : Set (PauliLabel 4) := fun p => p ∉ rotatedWords

private theorem rotatedSet_eq_image :
    rotatedSet = (frozenTransvectionChain turns) '' affineThirteen := by
  ext p
  change p ∉ rotatedWords ↔ p ∈ (frozenTransvectionChain turns) '' affineThirteen
  rw [← rotatedWords_eq,List.mem_map]
  constructor
  · intro hp
    let f := frozenTransvectionChain turns
    refine ⟨f.symm p, ?_, f.apply_symm_apply _⟩
    intro h
    exact hp ⟨f.symm p,h,f.apply_symm_apply _⟩
  · rintro ⟨q,hq,rfl⟩ ⟨x,hx,he⟩
    exact hq ((frozenTransvectionChain turns).injective he ▸ hx)

private theorem rotatedSet_form : ∀ q ∉ rotatedSet, ∃ p b, threeActiveCentralLabel p b = q := by
  have h : rotatedWords.all (fun q => decide (q 3 = 0 ∨ q 3 = 3)) = true := by decide
  intro q hq
  let p : PauliLabel 3 := fun i => q (Fin.castAdd 1 i)
  let b : Fin 2 := if q 3 = 0 then 0 else 1
  refine ⟨p,b,?_⟩
  funext i
  refine Fin.addCases (m := 3) (n := 1) ?_ ?_ i
  · intro j
    exact Fin.append_left _ _ _
  · intro j
    fin_cases j
    change (if b = 0 then (0 : Fin 4) else 3) = q 3
    have he : q 3 = 0 ∨ q 3 = 3 := of_decide_eq_true (List.all_eq_true.mp h q (Classical.not_not.mp hq))
    rcases he with he | he <;> simp [b,he]

private def affineFrequency : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2 where
  toFun x := (x 1).1 + (x 2).1
  map_add' _ _ := by change _ + _ + (_ + _) = _ + _ + (_ + _); abel
  map_smul' s x := by
    change s * (x 1).1 + s * (x 2).1 = s * ((x 1).1 + (x 2).1)
    exact (mul_add s (x 1).1 (x 2).1).symm

private def affineDirections : Finset (PauliLabel 3) :=
  {![1,0,0], ![3,0,0], ![0,3,0], ![1,3,0], ![1,0,3]}

private theorem affineFrequency_support :
    threeActiveFrequencySupport rotatedSet affineFrequency = affineDirections := by
  classical
  ext p
  simp only [threeActiveFrequencySupport,Finset.mem_filter,mem_univ,true_and]
  change (p ≠ 0 ∧ ¬ ¬ threeActiveCentralLabel p (selectedCentralBit affineFrequency p) ∈ rotatedWords) ↔ _
  rw [Classical.not_not]
  exact (show ∀ p : PauliLabel 3,
    (p ≠ 0 ∧ threeActiveCentralLabel p (selectedCentralBit affineFrequency p) ∈ rotatedWords) ↔
      p ∈ affineDirections by decide) p

private theorem affine_rotated_uda (hUDP : pauliUDP rotatedSet) : pauliUDA rotatedSet := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,hR⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨K,hK,_,hP,a,hEq⟩ := three_active_frequency_aggregate hH hpos hR rotatedSet_form affineFrequency
  rw [affineFrequency_support] at hEq
  have hsum : K = (a ![1,0,0] : ℂ) • pauliObservable ![1,0,0] +
      (a ![3,0,0] : ℂ) • pauliObservable ![3,0,0] +
      (a ![0,3,0] : ℂ) • pauliObservable ![0,3,0] +
      (a ![1,3,0] : ℂ) • pauliObservable ![1,3,0] +
      (a ![1,0,3] : ℂ) • pauliObservable ![1,0,3] := by
    rw [hEq,affineDirections,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    abel
  exact affine_three_qubit_pauli_sum_not_one_positive _ _ _ _ _ hK hsum hP

/-- This concrete rank-six mask obeys UDP implies UDA. -/
theorem affine_thirteen_uda (hUDP : pauliUDP affineThirteen) : pauliUDA affineThirteen := by
  classical
  by_contra hbad
  obtain ⟨s,hs,hu⟩ := frozenTransvectionChain_realized turns
  let U := pauliQuarterTurnChain turns
  let e := frozenTransvectionChain turns
  have hUDP' : pauliUDP rotatedSet := rotatedSet_eq_image ▸
    (pauliUDP_signed_unitary_iff U e s hs hu affineThirteen).mpr hUDP
  have hUDA' := affine_rotated_uda hUDP'
  obtain ⟨H,hH,hP,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hKer : InMeasurementKernel rotatedSet K := rotatedSet_eq_image ▸
    (inMeasurementKernel_signed_unitary_iff U e s hs hu affineThirteen H).mpr hH
  have hpos := (positiveCount_unitary_register U H hH.1 hKer.1).trans hP
  have hn : K ≠ 0 := by
    intro h
    have hz := hKer.1.eigenvalues_eq_zero_iff.mpr h
    have hcount : positiveCount hKer.1 = 0 := by
      unfold positiveCount
      exact Fintype.card_eq_zero_iff.mpr
        ⟨fun i => lt_irrefl (0 : ℝ) (by simpa only [congrFun hz i.val,Pi.zero_apply] using i.property)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia rotatedSet).mp hUDA' _ hKer hn).1
  omega

end PauliTomography

#print axioms PauliTomography.affine_thirteen_uda
#print axioms PauliTomography.affine_thirteen_card
