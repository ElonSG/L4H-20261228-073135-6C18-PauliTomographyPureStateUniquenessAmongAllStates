import RankSixSaturation
import RankSixPhysicalFrequency
import RankSixChartNormalization

open Finset

namespace PauliTomography

set_option maxRecDepth 2000

/-- The concrete certificates for a normalized chart are checked in its
own binary coordinates, before passing to a physical measurement set. -/
def RankSixTightFrequency (P : SixVector → SixVector → ZMod 2)
    (T : Finset SixFibreLabel) : Prop :=
  ∃ (u : SixVector) (k : ℕ) (e : Fin k × Bool ↪ SixVector),
    (selectedSixDirections T u).card = 4 + k ∧
    (∀ z, e z ∈ selectedSixDirections T u) ∧
    (∀ i, P (e (i,false)) (e (i,true)) ≠ 0) ∧
    ∃ q r : SixVector, q ∈ selectedSixDirections T u ∧ r ∈ selectedSixDirections T u ∧
      (∀ z, e z ≠ q) ∧ P q r ≠ 0

def RankSixLeafExclusion (P : SixVector → SixVector → ZMod 2)
    (T : Finset SixFibreLabel) : Prop :=
  (∃ u, rankSixGoodFrequency T u) ∨ RankSixTightFrequency P T ∨ RankSixCompleteQuartet P T

private theorem active_equiv_pair (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (x y : SixVector) :
    commutationPairing (rankSixActiveEquiv B x) (rankSixActiveEquiv B y) =
      rankSixChartPairing B x y := by
  rw [← threeActiveCentralLabel_pairing _ _ 0 0]
  change commutationPairing
      (threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (B.equivFun.symm x)) (rankSixBit 0))
      (threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (B.equivFun.symm y)) (rankSixBit 0)) = _
  rw [← rankSixChartLabel_spec B (x,0), ← rankSixChartLabel_spec B (y,0)]
  exact rankSixChartLabel_pairing B (x,0) (y,0)

private theorem active_complete_of_normalized (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (d x : SixVector) {S : Set (PauliLabel 4)} (hx : x ≠ 0)
    (h : ∀ z, (x,z) ∈ (rankSixChart B S).map (rankSixCentralShear d).toEmbedding) :
    rankSixActiveEquiv B x ∈ threeActiveComplete S := by
  apply threeActiveComplete_mem.mpr
  constructor
  · intro he
    have hm : B.equivFun.symm x = 0 := by
      have hh := congrArg (frozenBinaryEquiv 3) he
      exact (show B.equivFun.symm x = frozenBinaryEquiv 3 (0 : PauliLabel 3) from by
        simpa only [rankSixActiveEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.apply_symm_apply] using hh).trans
        (show frozenBinaryEquiv 3 (0 : PauliLabel 3) = 0 from rfl)
    exact hx (B.equivFun.symm.injective (hm.trans B.equivFun.symm.map_zero.symm))
  · intro z
    have hh := (rank_six_shear_labels_mem B d (rankSixCentralShear d (x,rankSixCentralEquiv z))).mp
      (h ((rankSixCentralShear d (x,rankSixCentralEquiv z)).2))
    rw [Equiv.symm_apply_apply, rankSixChartLabel_spec] at hh
    change threeActiveCentralLabel (rankSixActiveEquiv B x) (rankSixBit (rankSixCentralEquiv z)) ∉ S at hh
    exact (rankSixCentralEquiv.symm_apply_apply z) ▸ hh

theorem normalized_leaf_exclusion_forces_false
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (d : SixVector)
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hs : (omittedLabels S).card = 13)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (hpos : positiveCount hH.1 = 1) (hR : 2 < H.rank)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (he : RankSixLeafExclusion (rankSixChartPairing B)
      ((rankSixChart B S).map (rankSixCentralShear d).toEmbedding)) : False := by
  classical
  let T := (rankSixChart B S).map (rankSixCentralShear d).toEmbedding
  let f := rankSixActiveEquiv B
  rcases he with ⟨u,hu⟩ | ⟨u,k,e,hcard,hm,hpair,q,r,hq,hr,hnot,hcross⟩ |
    ⟨w,hw,hw0,hwsum,hwpair,hwall⟩
  · apply physical_rank_six_good_frequency_excludes_kernel B hH hpos hR hform (u-d)
    unfold rankSixGoodFrequency at hu ⊢
    rwa [selectedSixDirections_normalized] at hu
  · let L := physicalRankSixFrequency B (u-d)
    have hL : threeActiveFrequencySupport S L = (selectedSixDirections T u).image f := by
      rw [physical_rank_six_frequency_support,show T = _ from rfl,
        selectedSixDirections_normalized]
    have hmem (x : SixVector) (hx : x ∈ selectedSixDirections T u) :
        f x ∈ threeActiveFrequencySupport S L := by
      rw [hL]
      exact mem_image_of_mem _ hx
    apply no_thirteen_separation_of_tight_frequency_and_cross_edge hUDP hs hH hpos hR hform L k
      (e.trans f.toEmbedding) (fun z => hmem _ (hm z))
    · intro i
      exact (active_equiv_pair B _ _).symm ▸ hpair i
    · rw [hL,Finset.card_image_of_injective _ f.injective]
      exact hcard
    · exact hmem _ hq
    · exact hmem _ hr
    · exact fun z hz => hnot z (f.injective hz)
    · exact (active_equiv_pair B _ _).symm ▸ hcross

  · have hcompl (i : Fin 4) : f (w i) ∈ threeActiveComplete S :=
      active_complete_of_normalized B d (w i) (hw0 i) (hwall i)
    have hperm (i j : Fin 4) (hij : i ≠ j) : f (w i) ≠ f (w j) :=
      fun h => hij (hw (f.injective h))
    have hc (i j : Fin 4) : commutationPairing (f (w i)) (f (w j)) = 0 :=
      (active_equiv_pair B _ _).trans (hwpair i j)
    have hsum :
        pauliLabelAdd (pauliLabelAdd (f (w 0)) (f (w 1))) (f (w 2)) = f (w 3) := by
      have he (x : SixVector) : frozenBinaryEquiv 3 (f x) = B.equivFun.symm x :=
        (frozenBinaryEquiv 3).apply_symm_apply _
      apply (frozenBinaryEquiv 3).injective
      rw [frozenBinaryEquiv_add, frozenBinaryEquiv_add, he, he, he, he, ← map_add, ← map_add]
      congr 1
      have hfour : (∑ i, w i) = w 0 + w 1 + w 2 + w 3 := by
        simp only [Fin.sum_univ_succ]
        abel
      rw [hfour] at hwsum
      have hz : w 3 + w 3 = 0 := by
        ext i
        exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
      have h := congrArg (fun x => x + w 3) hwsum
      rwa [add_assoc, hz, add_zero, zero_add] at h
    exact not_udp_of_three_active_complete_quartet
      (hcompl 0) (hcompl 1) (hcompl 2) (hcompl 3)
      (hperm 0 1 (by decide)) (hperm 0 2 (by decide)) (hperm 1 2 (by decide))
      (hc 0 1) (hc 0 2) (hc 1 2) hsum hUDP

end PauliTomography

#print axioms PauliTomography.normalized_leaf_exclusion_forces_false
