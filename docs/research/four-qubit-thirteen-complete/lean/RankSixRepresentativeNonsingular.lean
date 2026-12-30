import RankSixGraphCensus

open Finset Matrix

namespace PauliTomography

def packedRepresentativeInverse : Fin rankSixCensusGraphRepresentatives.size → Nat :=
  ![1108378656, 18825118752, 27423441952, 14001800224, 31718540320, 33866026016, 27561853984, 23258629152, 5541889056, 31856952352, 14140212256, 34004438048, 16287697952, 7689374752, 14207386656, 31924126752, 16354872352, 34071612448, 25473289248, 7756549152, 3461450784, 21178190880, 5421041208, 31736104504, 14157776440, 31874516536, 5559453240, 23137781304, 1314498336, 31924660000, 7757082400, 19031238432, 34072145696, 32947191580, 33015447324, 14085470012, 27646605116, 5626640188, 15093120796, 19916439324, 7705870206, 27473556350, 10830560094, 22151050062, 30748586310, 33969813862, 34089189246]

def representativeInverse (r : Fin rankSixCensusGraphRepresentatives.size) :
    Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun i j => if (packedRepresentativeInverse r).testBit (6 * j.val + i.val) then 1 else 0

private def representativeEntryChecked (r : Fin 47) (i j : Fin 6) : Bool :=
  let s := Fin.cast rankSixCensusGraphRepresentative_count.symm r
  decide ((rankSixCensusMatrix rankSixCensusGraphRepresentatives[s] * representativeInverse s) i j =
    (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) i j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem representative_inverse_checked :
    (List.finRange 47).all (fun r => (List.finRange 6).all (fun i =>
      (List.finRange 6).all (representativeEntryChecked r i))) = true := by
  decide +kernel
theorem rankSixRepresentative_inverse_mul (r : Fin rankSixCensusGraphRepresentatives.size) :
    rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] * representativeInverse r = 1 := by
  ext i j
  let s := Fin.cast rankSixCensusGraphRepresentative_count r
  have h := List.all_eq_true.mp representative_inverse_checked s (by simp)
  have h := List.all_eq_true.mp h i (by simp)
  have h := List.all_eq_true.mp h j (by simp)
  simpa [representativeEntryChecked,s] using h

/-- Every listed representative has a verified inverse. -/
theorem rankSixCensusRepresentative_det_ne_zero (r : Fin rankSixCensusGraphRepresentatives.size) :
    (rankSixCensusMatrix rankSixCensusGraphRepresentatives[r]).det ≠ 0 := by
  have h := rankSixRepresentative_inverse_mul r
  intro hz
  have wrong := congrArg Matrix.det h
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at wrong
  exact zero_ne_one wrong

end PauliTomography

#print axioms PauliTomography.rankSixCensusRepresentative_det_ne_zero
