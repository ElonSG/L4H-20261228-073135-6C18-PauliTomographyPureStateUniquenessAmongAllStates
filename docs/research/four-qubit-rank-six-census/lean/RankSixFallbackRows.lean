import RankSixFallbackChunk00
import RankSixFallbackChunk01
import RankSixFallbackChunk02
import RankSixFallbackChunk03
import RankSixFallbackChunk04
import RankSixFallbackChunk05
import RankSixFallbackChunk06
import RankSixFallbackChunk07

namespace PauliTomography

def rankSixFallbackRows : List RankSixFallbackRow :=
  fallbackRows00 ++ fallbackRows01 ++ fallbackRows02 ++ fallbackRows03 ++
    fallbackRows04 ++ fallbackRows05 ++ fallbackRows06 ++ fallbackRows07

theorem rankSixFallbackRows_length : rankSixFallbackRows.length = 189 := by
  decide +kernel

theorem rankSixFallbackRows_exclude (row : RankSixFallbackRow)
    (h : row ∈ rankSixFallbackRows) :
    RankSixLeafExclusion (rankSixCensusPair row.graph.val) row.decodedLabels.toFinset := by
  apply row.excludes
  apply List.all_eq_true.mp _ row h
  simp only [rankSixFallbackRows, List.all_append, fallbackRows00_checked,
    fallbackRows01_checked, fallbackRows02_checked, fallbackRows03_checked,
    fallbackRows04_checked, fallbackRows05_checked, fallbackRows06_checked,
    fallbackRows07_checked, Bool.and_self]

end PauliTomography

#print axioms PauliTomography.rankSixFallbackRows_exclude
