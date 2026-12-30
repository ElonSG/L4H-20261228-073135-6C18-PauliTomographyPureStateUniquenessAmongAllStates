import RankSixCensusSearch

namespace PauliTomography

/-- Pack presence of physical labels into the corresponding low 128 bits. -/
def rankSixPhysicalLabelsMask : List (Fin 128) → Nat
  | [] => 0
  | q :: rest => (1 <<< q.val) ||| rankSixPhysicalLabelsMask rest

theorem rankSixPhysicalLabelsMask_testBit (labels : List (Fin 128)) (i : Fin 128) :
    (rankSixPhysicalLabelsMask labels).testBit i.val = decide (i ∈ labels) := by
  induction labels with
  | nil => simp [rankSixPhysicalLabelsMask]
  | cons q rest ih =>
    rw [rankSixPhysicalLabelsMask,Nat.testBit_or,ih,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons]
    exact or_congr_left ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

theorem rankSixPhysicalLabelsMask_lt (labels : List (Fin 128)) :
    rankSixPhysicalLabelsMask labels < 2 ^ 128 := by
  induction labels with
  | nil => decide
  | cons q rest ih =>
    rw [rankSixPhysicalLabelsMask, Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) q.isLt) ih

end PauliTomography

#print axioms PauliTomography.rankSixPhysicalLabelsMask_testBit
