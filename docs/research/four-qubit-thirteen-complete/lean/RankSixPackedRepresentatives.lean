import RankSixGraphWitnessData
import RankSixPackedLinear

open Matrix

namespace PauliTomography

private def packedGraphRepresentative : Fin rankSixCensusGraphRepresentatives.size → Nat :=
  ![1108378656, 1108378722, 1108382822, 1108644908, 1108644974, 1125422206,
    1108391270, 1108649256, 1108649322, 1108653356, 1108653422, 1125426488,
    1125426554, 1125430654, 1109178156, 1109178222, 1125689136, 1125689202,
    1125693236, 1125693302, 1125955388, 1125955454, 3307047480, 3307047546,
    3307051646, 3307055928, 3307055994, 3307060094, 1314498336, 1314498402,
    1314502502, 1314764654, 1331541886, 3427899494, 3444938878, 3428170094,
    3444943160, 3444943226, 3445472060, 3445472126, 7705870206, 7706418302,
    7706422650, 7706951550, 7774113402, 7774125950, 34089189246]

private def representativeGraphBit (code : Nat) (i j : Fin 6) : Bool :=
  i != j && code.testBit (rankSixCensusUpperIndex (min i j) (max i j)).val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem packedGraphBits_checked :
    ∀ r : Fin rankSixCensusGraphRepresentatives.size, ∀ i j : Fin 6,
      (packedGraphRepresentative r).testBit (6 * j.val + i.val) =
        representativeGraphBit rankSixCensusGraphRepresentatives[r] i j := by
  decide +kernel

private theorem packedGraphRepresentative_checked (r : Fin rankSixCensusGraphRepresentatives.size)
    (i j : Fin 6) :
    rankSixPackedMatrix (packedGraphRepresentative r) i j =
      rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] i j := by
  change (if (packedGraphRepresentative r).testBit (6 * j.val + i.val) then 1 else 0) = _
  rw [packedGraphBits_checked]
  by_cases h : i = j <;> simp [h, representativeGraphBit, rankSixCensusMatrix]

/-- Multiply a direction by the selected pairing matrix in packed form. -/
def rankSixApplyPackedRepresentative (r : Fin rankSixCensusGraphRepresentatives.size)
    (input : Nat) : Nat :=
  rankSixApplyPackedMatrix (packedGraphRepresentative r) input

theorem rankSixApplyPackedRepresentative_correct (r : Fin rankSixCensusGraphRepresentatives.size)
    (input : Nat) :
    rankSixBitVector (rankSixApplyPackedRepresentative r input) =
      rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] *ᵥ rankSixBitVector input := by
  unfold rankSixApplyPackedRepresentative
  rw [rankSixApplyPackedMatrix_correct, Matrix.ext (packedGraphRepresentative_checked r)]

end PauliTomography

#print axioms PauliTomography.rankSixApplyPackedRepresentative_correct
