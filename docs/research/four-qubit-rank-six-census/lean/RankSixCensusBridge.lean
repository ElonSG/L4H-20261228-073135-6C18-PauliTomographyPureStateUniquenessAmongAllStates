import RankSixGraphWitnessData

open Finset Matrix

namespace PauliTomography

def permuteSix (e : Equiv.Perm (Fin 6)) : SixVector ≃ SixVector where
  toFun x := fun i => x (e i)
  invFun x := fun i => x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def permuteSixLabels (e : Equiv.Perm (Fin 6)) : SixFibreLabel ≃ SixFibreLabel :=
  Equiv.prodCongr (permuteSix e) (Equiv.refl _)

private theorem permuteSix_dot (e : Equiv.Perm (Fin 6)) (x y : SixVector) :
    sixDot (permuteSix e x) (permuteSix e y) = sixDot x y :=
  Equiv.sum_comp e (fun i => x i * y i)

private theorem permuteSix_unit (e : Equiv.Perm (Fin 6)) (i : Fin 6) :
    permuteSix e (sixUnit i) = sixUnit (e.symm i) := by
  funext j
  simp [permuteSix,sixUnit,Pi.single_apply,Equiv.eq_symm_apply]

private theorem permuteSix_core (e : Equiv.Perm (Fin 6)) :
    rankSixCoreOmissions.map (permuteSixLabels e).toEmbedding = rankSixCoreOmissions := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨e.symm i,mem_univ _,Prod.ext (permuteSix_unit e i).symm rfl⟩
  · intro hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    refine mem_map.mpr ⟨(sixUnit (e i),0),mem_image_of_mem _ (mem_univ (e i)),?_⟩
    apply Prod.ext
    · change permuteSix e (sixUnit (e i)) = _
      rw [permuteSix_unit,Equiv.symm_apply_apply]
    · rfl

private theorem permuteSix_selected (e : Equiv.Perm (Fin 6)) (T : Finset SixFibreLabel) (u : SixVector) :
    selectedSixDirections (T.map (permuteSixLabels e).toEmbedding) (permuteSix e u) =
      (selectedSixDirections T u).map (permuteSix e).toEmbedding := by
  classical
  ext x
  simp only [selectedSixDirections,mem_image,mem_filter,mem_map]
  constructor
  · rintro ⟨p,⟨⟨q,hq,rfl⟩,h0,hz⟩,rfl⟩
    refine ⟨q.1,⟨q,⟨hq,?_,?_⟩,rfl⟩,rfl⟩
    · exact fun h => h0 (by change permuteSix e q.1 = 0; rw [h]; rfl)
    · exact hz.trans (permuteSix_dot e u q.1)
  · rintro ⟨_,⟨q,⟨hq,h0,hz⟩,rfl⟩,rfl⟩
    refine ⟨permuteSixLabels e q,⟨⟨q,hq,rfl⟩,?_,?_⟩,rfl⟩
    · exact fun h => h0 ((permuteSix e).injective (h.trans (show permuteSix e 0 = 0 from rfl).symm))
    · exact hz.trans (permuteSix_dot e u q.1).symm

theorem permuteSix_sum (e : Equiv.Perm (Fin 6)) (T : Finset SixVector) :
    (∑ x ∈ T.map (permuteSix e).toEmbedding, x) = permuteSix e (∑ x ∈ T, x) := by
  rw [Finset.sum_map]
  funext j
  rw [Finset.sum_apply]
  change (∑ x ∈ T, x (e j)) = (∑ x ∈ T, x) (e j)
  rw [Finset.sum_apply]

def rankSixCensusPair (code : Nat) (x y : SixVector) : ZMod 2 :=
  ∑ i, ∑ j, x i * rankSixCensusMatrix code i j * y j

def RankSixCensusGraphCoverage : Prop :=
  ∀ code : Fin 32768, (rankSixCensusMatrix code.val).det ≠ 0 →
    ∃ i : Fin rankSixCensusGraphRepresentatives.size, ∃ e : Equiv.Perm (Fin 6),
      ∀ a b, rankSixCensusMatrix rankSixCensusGraphRepresentatives[i] a b =
        rankSixCensusMatrix code.val (e a) (e b)

/-- A canonical graph and a corresponding linear relabeling cover
every active basis pairing. -/
theorem rank_six_census_basis_relabel (hGraph : RankSixCensusGraphCoverage)
    (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) :
    ∃ (r : Fin rankSixCensusGraphRepresentatives.size) (e : Equiv.Perm (Fin 6)),
      ∀ x y, rankSixCensusPair rankSixCensusGraphRepresentatives[r] (permuteSix e x) (permuteSix e y) =
        rankSixChartPairing B x y := by
  obtain ⟨code,hDet,hPair⟩ := rankSixChartPairing_eq_census_matrix B
  obtain ⟨r,e,he⟩ := hGraph code hDet
  refine ⟨r,e,fun x y => ?_⟩
  rw [hPair]
  unfold rankSixCensusPair
  simp only [he]
  change (∑ i, ∑ j, x (e i) * rankSixCensusMatrix code.val (e i) (e j) * y (e j)) = _
  simp_rw [show ∀ i, (∑ j, x (e i) * rankSixCensusMatrix code.val (e i) (e j) * y (e j)) =
      ∑ j, x (e i) * rankSixCensusMatrix code.val (e i) j * y j
      from fun i => Equiv.sum_comp e (fun j => x (e i) * rankSixCensusMatrix code.val (e i) j * y j)]
  exact Equiv.sum_comp e (fun i => ∑ j, x i * rankSixCensusMatrix code.val i j * y j)

/-- The normalized chart can be relabeled into one of the verified
47 bases. This preserves the support, absence of a fifth matching edge,
and the selected active directions for every translated frequency. -/
theorem rank_six_census_support_relabel {S : Set (PauliLabel 4)}
    (hGraph : RankSixCensusGraphCoverage)
    (hR : (omittedCommutationMatrix S).rank = 6) (hC : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hI : (0 : PauliLabel 4) ∈ S) (hZ : threeActiveCentralLabel 0 1 ∉ S)
    (hNo : ¬ ∃ f : Fin 5 × Bool ↪ PauliLabel 4, (∀ i, f i ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ∃ (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (d : SixVector)
      (r : Fin rankSixCensusGraphRepresentatives.size) (e : Equiv.Perm (Fin 6))
      (E : Finset SixFibreLabel),
      E.card = 6 ∧ (∀ q ∈ E, q.1 ≠ 0) ∧ Disjoint E rankSixCoreOmissions ∧
      ((rankSixChart B S).map (rankSixCentralShear d).toEmbedding).map (permuteSixLabels e).toEmbedding =
        insert (0,1) (rankSixCoreOmissions ∪ E) ∧
      (∀ x y, rankSixCensusPair rankSixCensusGraphRepresentatives[r] (permuteSix e x) (permuteSix e y) =
        rankSixChartPairing B x y) ∧
      (¬ ∃ f : Fin 5 × Bool ↪ SixFibreLabel,
        (∀ i, f i ∈ insert (0,1) (rankSixCoreOmissions ∪ E)) ∧
        ∀ i, rankSixCensusPair rankSixCensusGraphRepresentatives[r] (f (i,false)).1 (f (i,true)).1 ≠ 0) ∧
      ∀ u, selectedSixDirections (insert (0,1) (rankSixCoreOmissions ∪ E)) (permuteSix e u) =
        (selectedSixDirections (rankSixChart B S) (u-d)).map (permuteSix e).toEmbedding := by
  classical
  obtain ⟨B,d,E,hE,hE0,hED,hPart,hN,hSelect⟩ := rank_six_chart_thirteen_normal_form hR hC hform hI hZ hNo
  obtain ⟨r,e,hPair⟩ := rank_six_census_basis_relabel hGraph B
  let P := permuteSixLabels e
  let E' := E.map P.toEmbedding
  have hPart' : (insert (0,1) (rankSixCoreOmissions ∪ E)).map P.toEmbedding =
      insert (0,1) (rankSixCoreOmissions ∪ E') := by
    rw [Finset.map_insert,Finset.map_union,permuteSix_core]
    rfl
  refine ⟨B,d,r,e,E',by simpa [E'] using hE,?_,?_,?_,hPair,?_,?_⟩
  · intro q hq h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hq
    change permuteSix e p.1 = 0 at h
    exact hE0 p hp ((permuteSix e).injective (h.trans (show permuteSix e 0 = 0 from rfl).symm))
  · rw [← permuteSix_core e,Finset.disjoint_left]
    intro q hq hm
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hq
    exact Finset.disjoint_left.mp hED hp ((mem_map' P.toEmbedding).mp hm)
  · rw [hPart]
    exact hPart'
  · rintro ⟨f,hf,hfPair⟩
    apply hN
    refine ⟨f.trans P.symm.toEmbedding,fun i => ?_,fun i => ?_⟩
    · have h := hf i
      rw [← hPart'] at h
      obtain ⟨p,hp,hEq⟩ := mem_map.mp h
      have hh := congrArg P.symm hEq
      change P.symm (P p) = P.symm (f i) at hh
      rw [Equiv.symm_apply_apply] at hh
      exact hh ▸ hp
    · have h := hPair (P.symm (f (i,false))).1 (P.symm (f (i,true))).1
      have hfst (p : SixFibreLabel) : permuteSix e (P.symm p).1 = p.1 :=
        congrArg Prod.fst (P.apply_symm_apply p)
      rw [hfst,hfst] at h
      exact h ▸ hfPair i
  · intro u
    rw [← hPart',permuteSix_selected,hSelect]

end PauliTomography

#print axioms PauliTomography.rank_six_census_basis_relabel
#print axioms PauliTomography.rank_six_census_support_relabel
