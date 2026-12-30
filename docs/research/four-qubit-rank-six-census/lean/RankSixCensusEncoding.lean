import RankSixChartNormalization
import Mathlib.Data.Fin.VecNotation

open Finset Matrix

namespace PauliTomography

def rankSixCensusUpper : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),
    (1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def rankSixCensusUpperIndex (i j : Fin 6) : Fin 15 :=
  ⟨(i.val * (11-i.val) / 2 + j.val - (i.val+1)) % 15,Nat.mod_lt _ (by decide)⟩

theorem rankSixCensusUpper_lookup (i j : Fin 6) (h : i < j) :
    rankSixCensusUpper (rankSixCensusUpperIndex i j) = (i,j) :=
  (show ∀ i j : Fin 6, i < j → rankSixCensusUpper (rankSixCensusUpperIndex i j) = (i,j) by decide) i j h

/-- Decode the fifteen row-major upper-triangle bits of an alternating
six-by-six matrix. -/
def rankSixCensusMatrix (code : Nat) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i j => if i = j then 0 else
    if code.testBit (rankSixCensusUpperIndex (min i j) (max i j)).val then 1 else 0

private theorem graph_decode_upper (code : Nat) (k : Fin 15) :
    rankSixCensusMatrix code (rankSixCensusUpper k).1 (rankSixCensusUpper k).2 =
      if code.testBit k.val then 1 else 0 := by
  have h : ∀ k : Fin 15,
      (rankSixCensusUpper k).1 < (rankSixCensusUpper k).2 ∧
      rankSixCensusUpperIndex (rankSixCensusUpper k).1 (rankSixCensusUpper k).2 = k := by decide
  simp [rankSixCensusMatrix,(h k).1.ne,min_eq_left (h k).1.le,max_eq_right (h k).1.le,(h k).2]

/-- Every six-by-six alternating binary matrix has exactly the bit
layout used by the census. -/
theorem rankSixCensusMatrix_exists (A : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (hSym : ∀ i j, A i j = A j i) (hAlt : ∀ i, A i i = 0) :
    ∃ code : Fin 32768, rankSixCensusMatrix code.val = A := by
  let bits := List.ofFn fun k : Fin 15 => decide (A (rankSixCensusUpper k).1 (rankSixCensusUpper k).2 ≠ 0)
  let v := BitVec.ofBoolListLE bits
  have hv : v.toNat < 32768 := by
    have hh := v.isLt
    simpa [bits] using hh
  refine ⟨⟨v.toNat,hv⟩,?_⟩
  have hUp (i j : Fin 6) (h : i < j) :
      rankSixCensusMatrix v.toNat i j = A i j := by
    let k := rankSixCensusUpperIndex i j
    have hk := rankSixCensusUpper_lookup i j h
    have hBit : v.toNat.testBit k.val = decide (A i j ≠ 0) := by
      change v.getLsbD k.val = _
      rw [show v.getLsbD k.val = bits.getD k.val false from BitVec.getLsbD_ofBoolListLE,
        ← List.getElem_eq_getD (h := by simp [bits]) false]
      simp only [bits,List.getElem_ofFn]
      change decide (A (rankSixCensusUpper k).1 (rankSixCensusUpper k).2 ≠ 0) = _
      rw [hk]
    unfold rankSixCensusMatrix
    simp only [h.ne,ite_false,min_eq_left h.le,max_eq_right h.le,← show k = rankSixCensusUpperIndex i j from rfl,hBit]
    exact (show ∀ x : ZMod 2, (if decide (x ≠ 0) then 1 else 0) = x by decide) (A i j)
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact hUp i j h
  · simp [rankSixCensusMatrix,hAlt]
  · have hc : rankSixCensusMatrix v.toNat i j = rankSixCensusMatrix v.toNat j i := by
      simp only [rankSixCensusMatrix,min_comm,max_comm,eq_comm (b := j)]
    exact hc.trans ((hUp j i h).trans (hSym j i))

/-- A basis pairing induces the ordinary bilinear expression with its
six-by-six matrix in the census coordinates. -/
theorem rankSixChartPairing_eq_census_matrix
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) :
    ∃ code : Fin 32768,
      (rankSixCensusMatrix code.val).det ≠ 0 ∧
      ∀ x y : SixVector,
        rankSixChartPairing B x y = ∑ i, ∑ j, x i * rankSixCensusMatrix code.val i j * y j := by
  classical
  let A : Matrix (Fin 6) (Fin 6) (ZMod 2) := fun i j => frozenBinaryPairing (B i) (B j)
  obtain ⟨code,hCode⟩ := rankSixCensusMatrix_exists A (fun i j => frozenBinaryPairing_symm (B i) (B j))
    (fun i => frozenBinaryPairing_diag (B i))
  have hBil (x y : SixVector) : rankSixChartPairing B x y = ∑ i, ∑ j, x i * A i j * y j := by
    rw [Finset.sum_comm]
    unfold rankSixChartPairing
    rw [B.equivFun_symm_apply,B.equivFun_symm_apply]
    change binaryPairingLinear (∑ i, x i • B i) (∑ j, y j • B j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change y j * frozenBinaryPairing (∑ i, x i • B i) (B j) = _
    rw [frozenBinaryPairing_symm,show frozenBinaryPairing (B j) (∑ i, x i • B i) =
      ∑ i, frozenBinaryPairing (B j) (x i • B i) from map_sum (binaryPairingLinear (B j)) _ _,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [frozenBinaryPairing_smul_right,frozenBinaryPairing_symm (B j)]
    change y j * (x i * A i j) = x i * A i j * y j
    ring
  refine ⟨code,?_,fun x y => hCode.symm ▸ hBil x y⟩
  rw [hCode]
  intro hd
  obtain ⟨x,hx,hK⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hNull (y : SixVector) : rankSixChartPairing B y x = 0 := by
    rw [hBil]
    simp only [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_eq_zero (fun i _ => by
      change y i * (A *ᵥ x) i = 0
      rw [hK,Pi.zero_apply,mul_zero])
  have hX : B.equivFun.symm x ≠ 0 := fun hz => hx (B.equivFun.symm.injective (hz.trans B.equivFun.symm.map_zero.symm))
  obtain ⟨b,hb⟩ := frozenBinaryPairing_nondegenerate _ hX
  have he := hNull (B.equivFun b)
  unfold rankSixChartPairing at he
  rw [LinearEquiv.symm_apply_apply,frozenBinaryPairing_symm,hb] at he
  exact one_ne_zero he

end PauliTomography

#print axioms PauliTomography.rankSixCensusMatrix_exists
#print axioms PauliTomography.rankSixChartPairing_eq_census_matrix
