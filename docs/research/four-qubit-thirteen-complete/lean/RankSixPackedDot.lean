import RankSixPackedLinear

open Finset

namespace PauliTomography

/-- Binary dot product of the low six bits. -/
def rankSixPackedDot (a b : Nat) : Bool :=
  [0,1,2,3,4,5].foldr (fun i parity => xor ((a &&& b).testBit i) parity) false

theorem rankSixPackedDot_correct (a b : Nat) :
    (if rankSixPackedDot a b then (1 : ZMod 2) else 0) =
      sixDot (rankSixBitVector a) (rankSixBitVector b) := by
  let bit (x : Bool) : ZMod 2 := if x then 1 else 0
  have bitMul : ∀ x y : Bool, bit (x && y) = bit x * bit y := by decide +revert
  have parity : ∀ a b c d e f : Bool,
      bit (xor a (xor b (xor c (xor d (xor e (xor f false)))))) =
        bit a + (bit b + (bit c + (bit d + (bit e + bit f)))) := by decide +revert
  change bit (rankSixPackedDot a b) = ∑ i : Fin 6, bit (a.testBit i.val) * bit (b.testBit i.val)
  simp only [rankSixPackedDot, List.foldr_cons, List.foldr_nil, Nat.testBit_and, parity, bitMul,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem rankSixBitVector_and (input mask : Nat) (i : Fin 6) :
    rankSixBitVector (input &&& mask) i =
      if mask.testBit i.val then rankSixBitVector input i else 0 := by
  change (if (input &&& mask).testBit i.val then 1 else 0) = _
  rw [Nat.testBit_and]
  cases mask.testBit i.val
  · simp
  · simp
    rfl

theorem rankSixPackedSupported_iff {input : Nat} (hi : input < 64) (mask : Nat) :
    input &&& mask = input ↔
      ∀ i : Fin 6, rankSixBitVector input i ≠ 0 → mask.testBit i.val = true := by
  constructor
  · intro h i hNonzero
    have hBit := congrArg (fun n : Nat => n.testBit i.val) h
    have hInput : input.testBit i.val = true := by
      cases hI : input.testBit i.val
      · exact (hNonzero (show (if input.testBit i.val then 1 else 0) = 0 by simp [hI])).elim
      · rfl
    rwa [Nat.testBit_and, hInput, Bool.true_and] at hBit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    by_cases hn : n < 6
    · let i : Fin 6 := ⟨n,hn⟩
      cases hb : input.testBit n
      · simp
      · have hm := h i (show (if input.testBit n then (1 : ZMod 2) else 0) ≠ 0 by simp [hb])
        simpa using hm
    · have hWidth : 2^6 ≤ (2 : Nat)^n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (hi.trans_le hWidth), Bool.false_and]

end PauliTomography

#print axioms PauliTomography.rankSixPackedDot_correct
#print axioms PauliTomography.rankSixPackedSupported_iff
