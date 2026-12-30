import RankSixCensusEncoding

open Finset Matrix

namespace PauliTomography

private def packedBit (b : Bool) : ZMod 2 := if b then 1 else 0

def rankSixBitVector (n : Nat) : SixVector :=
  fun i => packedBit (n.testBit i.val)

def rankSixPackedMatrix (packed : Nat) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i j => packedBit (packed.testBit (6 * j.val + i.val))

private def packedColumn (packed : Nat) (j : Fin 6) : Nat :=
  (packed >>> (6 * j.val)) % 64

private def packedColumnsXor (packed input : Nat) (indices : List (Fin 6)) : Nat :=
  indices.foldr
    (fun j acc => if input.testBit j.val then packedColumn packed j ^^^ acc else acc) 0

/-- Read the six coordinate bits and XOR the corresponding columns. -/
def rankSixApplyPackedMatrix (packed input : Nat) : Nat :=
  packedColumnsXor packed input [0,1,2,3,4,5]

private theorem packedBit_xor (x y : Bool) :
    packedBit (xor x y) = packedBit x + packedBit y :=
  (show ∀ a b : Bool, packedBit (xor a b) = packedBit a + packedBit b by decide) x y

theorem rankSixBitVector_injective {a b : Nat} (ha : a < 64) (hb : b < 64)
    (h : rankSixBitVector a = rankSixBitVector b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · exact (show Function.Injective packedBit by decide) (congrFun h ⟨i,hi⟩)
  · have hWidth : 2^6 ≤ (2 : Nat)^i :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hWidth),
      Nat.testBit_lt_two_pow (hb.trans_le hWidth)]

theorem rankSixApplyPackedMatrix_lt (packed input : Nat) :
    rankSixApplyPackedMatrix packed input < 64 := by
  have foldBound (indices : List (Fin 6)) :
      packedColumnsXor packed input indices < 64 := by
    induction indices with
    | nil => exact (show 0 < 64 by decide)
    | cons j rest ih =>
      change (if input.testBit j.val then packedColumn packed j ^^^ packedColumnsXor packed input rest
        else packedColumnsXor packed input rest) < 64
      by_cases h : input.testBit j.val = true
      · rw [ite_eq_left h]
        exact Nat.xor_lt_two_pow (n := 6) (Nat.mod_lt _ (by decide)) ih
      · rwa [ite_eq_right h]
  exact foldBound _

private theorem testBit_packedColumn (packed : Nat) (j i : Fin 6) :
    (packedColumn packed j).testBit i.val = packed.testBit (6 * j.val + i.val) := by
  rw [packedColumn, show (64 : Nat) = 2^6 by decide, Nat.testBit_mod_two_pow]
  rw [decide_eq_true i.isLt, Bool.true_and, Nat.testBit_shiftRight]

private theorem packedColumnsXor_bit (packed input : Nat) (i : Fin 6) (indices : List (Fin 6)) :
    rankSixBitVector (packedColumnsXor packed input indices) i =
      (indices.map fun j => rankSixPackedMatrix packed i j * rankSixBitVector input j).sum := by
  induction indices with
  | nil => simp [rankSixBitVector, packedColumnsXor, packedBit]
  | cons j rest ih =>
    have hcol : rankSixPackedMatrix packed i j =
        rankSixBitVector (packedColumn packed j) i := by
      simp only [rankSixPackedMatrix, rankSixBitVector, testBit_packedColumn]
    by_cases h : input.testBit j.val = true
    · have he : packedColumnsXor packed input (j :: rest) =
          packedColumn packed j ^^^ packedColumnsXor packed input rest := by
        simp [packedColumnsXor, h]
      rw [he, List.map_cons, List.sum_cons, ← ih, hcol]
      change packedBit ((packedColumn packed j ^^^ packedColumnsXor packed input rest).testBit i.val) = _
      rw [Nat.testBit_xor, packedBit_xor]
      simp [rankSixBitVector, h, packedBit]
    · have hFalse : input.testBit j.val = false := Bool.eq_false_iff.mpr h
      have he : packedColumnsXor packed input (j :: rest) = packedColumnsXor packed input rest := by
        simp [packedColumnsXor, hFalse]
      rw [he, ih, List.map_cons, List.sum_cons]
      simp [rankSixBitVector, hFalse, packedBit]

/-- The packed evaluator computes the ordinary matrix action in the
same six coordinates as the chart pairing. -/
theorem rankSixApplyPackedMatrix_correct (packed input : Nat) :
    rankSixBitVector (rankSixApplyPackedMatrix packed input) =
      rankSixPackedMatrix packed *ᵥ rankSixBitVector input := by
  funext i
  rw [rankSixApplyPackedMatrix, packedColumnsXor_bit]
  change ([0,1,2,3,4,5].map (fun j : Fin 6 =>
    rankSixPackedMatrix packed i j * rankSixBitVector input j)).sum =
      ∑ j, rankSixPackedMatrix packed i j * rankSixBitVector input j
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

end PauliTomography

#print axioms PauliTomography.rankSixApplyPackedMatrix_correct
