import RankSixIntrinsicLeaf
import RankSixCensusBridge

namespace PauliTomography

structure RankSixFallbackRow where
  graph : Fin 32768
  frequency : Fin 64
  labels : List (Fin 128)

def RankSixFallbackRow.decodedLabels (row : RankSixFallbackRow) : List SixFibreLabel :=
  row.labels.map decodeSixCensusLabel

def RankSixFallbackRow.selectedFrequency (row : RankSixFallbackRow) : SixVector :=
  (decodeSixCensusLabel ⟨2 * row.frequency.val, by have := row.frequency.isLt; omega⟩).1

def RankSixFallbackRow.checked (row : RankSixFallbackRow) : Bool :=
  decide row.labels.Nodup &&
    censusLeafFrequency (rankSixCensusPair row.graph.val) row.decodedLabels row.selectedFrequency

theorem RankSixFallbackRow.excludes (row : RankSixFallbackRow) (h : row.checked = true) :
    RankSixLeafExclusion (rankSixCensusPair row.graph.val) row.decodedLabels.toFinset := by
  obtain ⟨hn, hw⟩ := Bool.and_eq_true_iff.mp h
  have hlabels : row.decodedLabels.Nodup :=
    (of_decide_eq_true hn : row.labels.Nodup).map sixCensusLabelEquiv.injective
  exact censusLeafFrequency_sound _ _ hlabels _ hw

end PauliTomography

#print axioms PauliTomography.RankSixFallbackRow.excludes
