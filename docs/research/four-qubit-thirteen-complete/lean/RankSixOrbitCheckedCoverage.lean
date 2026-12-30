import RankSixOrbitChart00
import RankSixOrbitChart01
import RankSixOrbitChart02
import RankSixOrbitChart03
import RankSixOrbitChart04
import RankSixOrbitChart05
import RankSixOrbitChart06
import RankSixOrbitChart07
import RankSixOrbitChart08
import RankSixOrbitChart09
import RankSixOrbitChart10
import RankSixOrbitChart11
import RankSixOrbitChart12
import RankSixOrbitChart13
import RankSixOrbitChart14
import RankSixOrbitChart15
import RankSixOrbitChart16
import RankSixOrbitChart17
import RankSixOrbitChart18
import RankSixOrbitChart19
import RankSixOrbitChart20
import RankSixOrbitChart21
import RankSixOrbitChart22
import RankSixOrbitChart23
import RankSixOrbitChart24
import RankSixOrbitChart25
import RankSixOrbitChart26
import RankSixOrbitChart27
import RankSixOrbitChart28
import RankSixOrbitChart29
import RankSixOrbitChart30
import RankSixOrbitChart31
import RankSixOrbitChart32
import RankSixOrbitChart33
import RankSixOrbitChart34
import RankSixOrbitChart35
import RankSixOrbitChart36
import RankSixOrbitChart37
import RankSixOrbitChart38
import RankSixOrbitChart39
import RankSixOrbitChart40
import RankSixOrbitChart41
import RankSixOrbitChart42
import RankSixOrbitChart43
import RankSixOrbitChart44
import RankSixOrbitChart45
import RankSixOrbitChart46
import FourQubitThirteenCensusBoundary

open Finset

namespace PauliTomography

theorem rankSixOrbitCheckedCoverage : RankSixCensusLeafCoverage := by
  apply rankSix_tutte_orbit_coverage_of_checks List.cons id (fun _ _ => rfl)
    verifyRankSixPackedTutteLeaf (fun code labels hN h => verifyRankSixPackedTutteLeaf_sound code labels hN h)
  · intro r m n h
    fin_cases r
    · exact rankSixOrbitChart00Rank2 m n h
    · exact rankSixOrbitChart01Rank2 m n h
    · exact rankSixOrbitChart02Rank2 m n h
    · exact rankSixOrbitChart03Rank2 m n h
    · exact rankSixOrbitChart04Rank2 m n h
    · exact rankSixOrbitChart05Rank2 m n h
    · exact rankSixOrbitChart06Rank2 m n h
    · exact rankSixOrbitChart07Rank2 m n h
    · exact rankSixOrbitChart08Rank2 m n h
    · exact rankSixOrbitChart09Rank2 m n h
    · exact rankSixOrbitChart10Rank2 m n h
    · exact rankSixOrbitChart11Rank2 m n h
    · exact rankSixOrbitChart12Rank2 m n h
    · exact rankSixOrbitChart13Rank2 m n h
    · exact rankSixOrbitChart14Rank2 m n h
    · exact rankSixOrbitChart15Rank2 m n h
    · exact rankSixOrbitChart16Rank2 m n h
    · exact rankSixOrbitChart17Rank2 m n h
    · exact rankSixOrbitChart18Rank2 m n h
    · exact rankSixOrbitChart19Rank2 m n h
    · exact rankSixOrbitChart20Rank2 m n h
    · exact rankSixOrbitChart21Rank2 m n h
    · exact rankSixOrbitChart22Rank2 m n h
    · exact rankSixOrbitChart23Rank2 m n h
    · exact rankSixOrbitChart24Rank2 m n h
    · exact rankSixOrbitChart25Rank2 m n h
    · exact rankSixOrbitChart26Rank2 m n h
    · exact rankSixOrbitChart27Rank2 m n h
    · exact rankSixOrbitChart28Rank2 m n h
    · exact rankSixOrbitChart29Rank2 m n h
    · exact rankSixOrbitChart30Rank2 m n h
    · exact rankSixOrbitChart31Rank2 m n h
    · exact rankSixOrbitChart32Rank2 m n h
    · exact rankSixOrbitChart33Rank2 m n h
    · exact rankSixOrbitChart34Rank2 m n h
    · exact rankSixOrbitChart35Rank2 m n h
    · exact rankSixOrbitChart36Rank2 m n h
    · exact rankSixOrbitChart37Rank2 m n h
    · exact rankSixOrbitChart38Rank2 m n h
    · exact rankSixOrbitChart39Rank2 m n h
    · exact rankSixOrbitChart40Rank2 m n h
    · exact rankSixOrbitChart41Rank2 m n h
    · exact rankSixOrbitChart42Rank2 m n h
    · exact rankSixOrbitChart43Rank2 m n h
    · exact rankSixOrbitChart44Rank2 m n h
    · exact rankSixOrbitChart45Rank2 m n h
    · exact rankSixOrbitChart46Rank2 m n h
  · intro r m n h
    fin_cases r
    · exact rankSixOrbitChart00Rank3 m n h
    · exact rankSixOrbitChart01Rank3 m n h
    · exact rankSixOrbitChart02Rank3 m n h
    · exact rankSixOrbitChart03Rank3 m n h
    · exact rankSixOrbitChart04Rank3 m n h
    · exact rankSixOrbitChart05Rank3 m n h
    · exact rankSixOrbitChart06Rank3 m n h
    · exact rankSixOrbitChart07Rank3 m n h
    · exact rankSixOrbitChart08Rank3 m n h
    · exact rankSixOrbitChart09Rank3 m n h
    · exact rankSixOrbitChart10Rank3 m n h
    · exact rankSixOrbitChart11Rank3 m n h
    · exact rankSixOrbitChart12Rank3 m n h
    · exact rankSixOrbitChart13Rank3 m n h
    · exact rankSixOrbitChart14Rank3 m n h
    · exact rankSixOrbitChart15Rank3 m n h
    · exact rankSixOrbitChart16Rank3 m n h
    · exact rankSixOrbitChart17Rank3 m n h
    · exact rankSixOrbitChart18Rank3 m n h
    · exact rankSixOrbitChart19Rank3 m n h
    · exact rankSixOrbitChart20Rank3 m n h
    · exact rankSixOrbitChart21Rank3 m n h
    · exact rankSixOrbitChart22Rank3 m n h
    · exact rankSixOrbitChart23Rank3 m n h
    · exact rankSixOrbitChart24Rank3 m n h
    · exact rankSixOrbitChart25Rank3 m n h
    · exact rankSixOrbitChart26Rank3 m n h
    · exact rankSixOrbitChart27Rank3 m n h
    · exact rankSixOrbitChart28Rank3 m n h
    · exact rankSixOrbitChart29Rank3 m n h
    · exact rankSixOrbitChart30Rank3 m n h
    · exact rankSixOrbitChart31Rank3 m n h
    · exact rankSixOrbitChart32Rank3 m n h
    · exact rankSixOrbitChart33Rank3 m n h
    · exact rankSixOrbitChart34Rank3 m n h
    · exact rankSixOrbitChart35Rank3 m n h
    · exact rankSixOrbitChart36Rank3 m n h
    · exact rankSixOrbitChart37Rank3 m n h
    · exact rankSixOrbitChart38Rank3 m n h
    · exact rankSixOrbitChart39Rank3 m n h
    · exact rankSixOrbitChart40Rank3 m n h
    · exact rankSixOrbitChart41Rank3 m n h
    · exact rankSixOrbitChart42Rank3 m n h
    · exact rankSixOrbitChart43Rank3 m n h
    · exact rankSixOrbitChart44Rank3 m n h
    · exact rankSixOrbitChart45Rank3 m n h
    · exact rankSixOrbitChart46Rank3 m n h

theorem four_qubit_uda_of_udp_at_most_thirteen
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S)
    (hCard : (omittedLabels S).card ≤ 13) : pauliUDA S :=
  four_qubit_uda_of_udp_at_most_thirteen_of_census rankSixOrbitCheckedCoverage hUDP hCard

end PauliTomography

#print axioms PauliTomography.rankSixOrbitCheckedCoverage
#print axioms PauliTomography.four_qubit_uda_of_udp_at_most_thirteen
