import RankSixGraphWitnessData

open Finset Matrix

namespace PauliTomography

private def graphEntry (code i j : Nat) : Bool :=
  let low := min i j
  let high := max i j
  i != j && code.testBit ((low * (11-low) / 2 + high - (low+1)) % 15)

private def decodeKernelVector (v : Nat) : SixVector :=
  fun i => if v.testBit i.val then 1 else 0

private def kernelParity (code v i : Nat) : Bool :=
  List.foldl (fun acc j => xor acc (graphEntry code i j && v.testBit j)) false [0,1,2,3,4,5]

private theorem graphEntry_correct (code : Nat) (i j : Fin 6) :
    rankSixCensusMatrix code i j = if graphEntry code i.val j.val then 1 else 0 := by
  unfold rankSixCensusMatrix graphEntry
  by_cases h : i = j
  · simp [h]
  · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [h,hv,rankSixCensusUpperIndex]
    rfl

private theorem kernelParity_correct (code v : Nat) (i : Fin 6) :
    (rankSixCensusMatrix code *ᵥ decodeKernelVector v) i = if kernelParity code v i.val then 1 else 0 := by
  have hMul : ∀ a b : Bool,
      (if a then (1 : ZMod 2) else 0) * (if b then 1 else 0) = if a && b then 1 else 0 := by decide
  let bit (a : Bool) : ZMod 2 := if a then 1 else 0
  have hParity : ∀ a b c d e f : Bool,
      bit a + (bit b + (bit c + (bit d + (bit e + bit f)))) =
        bit (List.foldl xor false [a,b,c,d,e,f]) := by decide +revert
  change ∑ j : Fin 6, rankSixCensusMatrix code i j * decodeKernelVector v j = _
  simp_rw [graphEntry_correct,decodeKernelVector,hMul]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  exact hParity
    (graphEntry code i.val 0 && v.testBit 0) (graphEntry code i.val 1 && v.testBit 1)
    (graphEntry code i.val 2 && v.testBit 2) (graphEntry code i.val 3 && v.testBit 3)
    (graphEntry code i.val 4 && v.testBit 4) (graphEntry code i.val 5 && v.testBit 5)

private theorem small_kernel_vector_nonzero (v : Fin 64) (hv : v ≠ 0) :
    decodeKernelVector v.val ≠ 0 :=
  (show ∀ q : Fin 64, q ≠ 0 → decodeKernelVector q.val ≠ 0 by decide) v hv

private def packedPermutation (p i : Nat) : Nat := (p / (8 ^ i)) % 8

private def checkPermutation (p : Nat) : Bool :=
  [0,1,2,3,4,5].all fun i => decide (packedPermutation p i < 6) &&
    [0,1,2,3,4,5].all fun j => i == j || packedPermutation p i != packedPermutation p j

private def checkGraphCertificate (code cert : Nat) : Bool :=
  if cert < 64 then
    cert != 0 && [0,1,2,3,4,5].all fun i => !kernelParity code cert i
  else
    let index := (cert-64) % 64
    let p := (cert-64) / 64
    let representative := rankSixCensusGraphRepresentatives[index]?.getD 0
    (decide (index < rankSixCensusGraphRepresentatives.size) &&
    checkPermutation p) && (List.finRange 15).all fun k =>
      let (i,j) := rankSixCensusUpper k
      graphEntry representative i.val j.val ==
        graphEntry code (packedPermutation p i.val) (packedPermutation p j.val)

private def graphCertificateAt (code : Nat) : Nat :=
  let block := rankSixCensusGraphWitnessBlocks[code / 128]?.getD #[]
  block[code % 128]?.getD 0

def rankSixGraphCheckedBlock (block : Nat) : Bool :=
  (List.range 128).all fun j =>
    let code := block*128+j
    checkGraphCertificate code (graphCertificateAt code)

private theorem small_list_mem (i : Fin 6) : i.val ∈ ([0,1,2,3,4,5] : List Nat) :=
  (show ∀ j : Fin 6, j.val ∈ ([0,1,2,3,4,5] : List Nat) by decide) i

private theorem graph_certificate_gives_representative (code : Fin 32768)
    (hDet : (rankSixCensusMatrix code.val).det ≠ 0)
    (cert : Nat) (h : checkGraphCertificate code.val cert = true) :
    ∃ i : Fin rankSixCensusGraphRepresentatives.size, ∃ e : Equiv.Perm (Fin 6),
      ∀ a b, rankSixCensusMatrix rankSixCensusGraphRepresentatives[i] a b =
        rankSixCensusMatrix code.val (e a) (e b) := by
  by_cases hl : cert < 64
  · simp only [checkGraphCertificate,ite_eq_left hl,Bool.and_eq_true,ne_eq,bne_iff_ne] at h
    let v : Fin 64 := ⟨cert,hl⟩
    have hno : decodeKernelVector v.val ≠ 0 := small_kernel_vector_nonzero v (fun he => h.1 (congrArg Fin.val he))
    have hker : rankSixCensusMatrix code.val *ᵥ decodeKernelVector v.val = 0 := by
      funext j
      rw [kernelParity_correct]
      have he := List.all_eq_true.mp h.2 j.val (small_list_mem j)
      simp at he
      rw [show v.val = cert from rfl,he]
      rfl
    exact (hDet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨decodeKernelVector v.val,hno,hker⟩)).elim
  · let index := (cert-64) % 64
    let p := (cert-64) / 64
    simp only [checkGraphCertificate,ite_eq_right hl,Bool.and_eq_true,decide_eq_true_eq] at h
    let i : Fin rankSixCensusGraphRepresentatives.size := ⟨index,h.1.1⟩
    have hP (j : Fin 6) := List.all_eq_true.mp h.1.2 j.val (small_list_mem j)
    have hPB (j : Fin 6) : packedPermutation p j.val < 6 := by
      simpa using (Bool.and_eq_true_iff.mp (hP j)).1
    let f (j : Fin 6) : Fin 6 := ⟨packedPermutation p j.val,hPB j⟩
    have hf : Function.Injective f := by
      intro a b he
      have hPair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hP a)).2 b.val (small_list_mem b)
      have hVal : packedPermutation p a.val = packedPermutation p b.val := congrArg Fin.val he
      change (a.val == b.val || packedPermutation p a.val != packedPermutation p b.val) = true at hPair
      simp [hVal] at hPair
      exact Fin.ext hPair
    let e := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
    have hEntries (a b : Fin 6) (hab : a < b) :
        rankSixCensusMatrix rankSixCensusGraphRepresentatives[i] a b =
          rankSixCensusMatrix code.val (e a) (e b) := by
      let k := rankSixCensusUpperIndex a b
      have hek := rankSixCensusUpper_lookup a b hab
      have hg := List.all_eq_true.mp h.2 k (by simp)
      have hC : rankSixCensusGraphRepresentatives[index]?.getD 0 = rankSixCensusGraphRepresentatives[i] := by
        rw [getElem?_pos rankSixCensusGraphRepresentatives index h.1.1,Option.getD_some]
        rfl
      change (graphEntry (rankSixCensusGraphRepresentatives[index]?.getD 0)
          (rankSixCensusUpper k).1.val (rankSixCensusUpper k).2.val ==
        graphEntry code.val (packedPermutation p (rankSixCensusUpper k).1.val)
          (packedPermutation p (rankSixCensusUpper k).2.val)) = true at hg
      rw [hC,hek] at hg
      rw [graphEntry_correct,graphEntry_correct]
      have he := beq_iff_eq.mp hg
      exact congrArg (fun value : Bool => if value then (1 : ZMod 2) else 0) he
    refine ⟨i,e,fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact hEntries a b hab
    · simp [rankSixCensusMatrix]
    · have hSym (n : Nat) (x y : Fin 6) : rankSixCensusMatrix n x y = rankSixCensusMatrix n y x := by
        simp only [rankSixCensusMatrix,min_comm,max_comm,eq_comm (b := y)]
      rw [hSym _ a b,hSym _ (e a) (e b)]
      exact hEntries b a hab

/-- The 47 listed graph codes cover every nonsingular alternating
six-by-six binary matrix up to a simultaneous permutation of rows
and columns. -/
theorem rankSixCensusGraph_representative (code : Fin 32768)
    (hChecked : ∀ block : Fin 256, rankSixGraphCheckedBlock block.val = true)
    (hDet : (rankSixCensusMatrix code.val).det ≠ 0) :
    ∃ i : Fin rankSixCensusGraphRepresentatives.size, ∃ e : Equiv.Perm (Fin 6),
      ∀ a b, rankSixCensusMatrix rankSixCensusGraphRepresentatives[i] a b =
        rankSixCensusMatrix code.val (e a) (e b) := by
  let b : Fin 256 := ⟨code.val / 128,by have h := code.isLt; omega⟩
  have hb := hChecked b
  have hj : code.val % 128 ∈ List.range 128 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp hb (code.val % 128) hj
  have hCode : b.val * 128 + code.val % 128 = code.val := by
    change (code.val / 128) * 128 + code.val % 128 = code.val
    omega
  change checkGraphCertificate (b.val * 128 + code.val % 128)
    (graphCertificateAt (b.val * 128 + code.val % 128)) = true at h
  rw [hCode] at h
  exact graph_certificate_gives_representative code hDet _ h

theorem rankSixCensusGraphRepresentative_count : rankSixCensusGraphRepresentatives.size = 47 := by decide

end PauliTomography

#print axioms PauliTomography.rankSixCensusGraph_representative
#print axioms PauliTomography.rankSixCensusGraphRepresentative_count
