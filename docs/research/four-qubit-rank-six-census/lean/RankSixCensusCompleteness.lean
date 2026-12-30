import RankSixCensusLeafTransport
import RankSixIntrinsicMatching
import RetainedCentreThirteen

open Finset Matrix Unitary

set_option maxRecDepth 1024

namespace PauliTomography

/-- The exact finite obligation for a rank-six census argument. The
normalized chart consists of the central axis, six fixed basis labels
and six additional noncentral labels. -/
def RankSixCensusLeafCoverage : Prop :=
  ∀ (r : Fin rankSixCensusGraphRepresentatives.size) (E : Finset SixFibreLabel),
    E.card = 6 →
    (∀ q ∈ E, q.1 ≠ 0) →
    Disjoint E rankSixCoreOmissions →
    let T := insert (0,1) (rankSixCoreOmissions ∪ E)
    let P := rankSixCensusPair rankSixCensusGraphRepresentatives[r]
    sixMatchingFour P T →
    ¬ RankSixHasFivePairs P T →
    RankSixLeafExclusion P T

private theorem rank_six_census_preserves_four_pairs {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hC : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (d : SixVector)
    (e : Equiv.Perm (Fin 6)) (T : Finset SixFibreLabel)
    (P : SixVector → SixVector → ZMod 2)
    (hRelabel : ((rankSixChart B S).map (rankSixCentralShear d).toEmbedding).map
      (permuteSixLabels e).toEmbedding = T)
    (hPair : ∀ x y, P (permuteSix e x) (permuteSix e y) = rankSixChartPairing B x y) :
    sixMatchingFour P T := by
  classical
  obtain ⟨f,hf,hfPair⟩ := (four_qubit_matching_number_four_at_thirteen hUDP hbad hC).1
  have hChoose (i : Fin 4 × Bool) : ∃ q : SixFibreLabel, rankSixChartLabel B q = f i := by
    obtain ⟨p,b,he⟩ := hform (f i) (hf i)
    refine ⟨(rankSixPhysicalEquiv B).symm (p,b),?_⟩
    simpa [rankSixChartLabel] using he
  choose q hq using hChoose
  let g : Fin 4 × Bool ↪ SixFibreLabel :=
    ⟨q,fun a b he => f.injective ((hq a).symm.trans ((congrArg (rankSixChartLabel B) he).trans (hq b)))⟩
  let u := (rankSixCentralShear d).trans (permuteSixLabels e)
  refine ⟨g.trans u.toEmbedding,fun i => ?_,fun i => ?_⟩
  · rw [← hRelabel]
    exact mem_map_of_mem _ (mem_map_of_mem _ ((rankSixChart_mem B S _).mpr (hq i ▸ hf i)))
  · change P (permuteSix e (q (i,false)).1) (permuteSix e (q (i,true)).1) ≠ 0
    rw [hPair,← rankSixChartLabel_pairing,hq,hq]
    exact hfPair i

/-- The two explicit coverage obligations, together with the already
checked spectral exclusions, would close the aligned rank-six case. -/
theorem rank_six_aligned_uda_of_census
    (hGraph : RankSixCensusGraphCoverage) (hCoverage : RankSixCensusLeafCoverage)
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hR : (omittedCommutationMatrix S).rank = 6)
    (hC : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hZ : threeActiveCentralLabel 0 1 ∉ S) : pauliUDA S := by
  by_contra hbad
  have hI := identity_retained_at_thirteen hUDP hbad hC
  have hNo := (four_qubit_exactly_thirteen_rank_possibilities hUDP hbad hC).2
  obtain ⟨B,d,r,e,E,hE,hE0,hED,hRelabel,hPair,hNo',hSelect⟩ :=
    rank_six_census_support_relabel hGraph hR hC hform hI hZ hNo
  have hFour := rank_six_census_preserves_four_pairs hUDP hbad hC hform B d e _ _ hRelabel hPair
  have hLeaf := hCoverage r E hE hE0 hED hFour hNo'
  have hSel u := (hSelect u).trans (congrArg (fun t => t.map (permuteSix e).toEmbedding)
    (selectedSixDirections_normalized (rankSixChart B S) d u).symm)
  have h := rank_six_census_leaf_transport B e _ _ _ hPair hRelabel hSel hLeaf
  obtain ⟨H,hH,hpos,hrank⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  exact normalized_leaf_exclusion_forces_false B d hUDP hC hH hpos hrank hform h

end PauliTomography

#print axioms PauliTomography.rank_six_aligned_uda_of_census
