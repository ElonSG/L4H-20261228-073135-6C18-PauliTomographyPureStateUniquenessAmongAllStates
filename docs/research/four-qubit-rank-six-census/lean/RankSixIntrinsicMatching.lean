import RankSixCensusSearch

open Finset

namespace PauliTomography

/-- A full predicate for a checked list of disjoint graph edges. -/
private def ValidPairList (pair : SixVector → SixVector → ZMod 2)
    (vertices : List SixFibreLabel) (k : ℕ) (edges : List (SixFibreLabel × SixFibreLabel)) : Prop :=
  edges.length = k ∧
    (∀ p ∈ edges, p.1 ∈ vertices ∧ p.2 ∈ vertices ∧ pair p.1.1 p.2.1 ≠ 0) ∧
    (edges.flatMap fun p => [p.1,p.2]).Nodup

/-- Deterministic skip-or-pair search for a disjoint-edge witness.
The fuel bounds recursion through deleting available vertices. -/
def sixCensusFindMatching
    (edge : SixFibreLabel → SixFibreLabel → Bool) (fuel k : ℕ)
    (vertices : List SixFibreLabel) : Option (List (SixFibreLabel × SixFibreLabel)) :=
  match k with
  | 0 => some []
  | k+1 =>
    match fuel, vertices with
    | fuel+1, x :: rest =>
      if rest.length < 2*k+1 then none
      else
        let candidates := rest.filter fun y => x != y && edge x y
        let found := candidates.findSome? fun y =>
          (sixCensusFindMatching edge fuel k (rest.erase y)).map fun restEdges => (x,y) :: restEdges
        found.orElse fun _ => sixCensusFindMatching edge fuel (k+1) rest
    | _, _ => none

private theorem findMatching_sound
    (pair : SixVector → SixVector → ZMod 2) (edge : SixFibreLabel → SixFibreLabel → Bool)
    (he : ∀ x y, edge x y = true → pair x.1 y.1 ≠ 0) :
    ∀ fuel k vertices edges, vertices.Nodup →
      sixCensusFindMatching edge fuel k vertices = some edges →
      ValidPairList pair vertices k edges := by
  intro fuel
  induction fuel with
  | zero =>
    intro k vertices edges _ h
    cases k with
    | zero =>
      have hEq : edges = [] := by simpa [sixCensusFindMatching] using h.symm
      subst edges
      simp [ValidPairList]
    | succ n => simp [sixCensusFindMatching] at h
  | succ fuel ih =>
    intro k vertices edges hN h
    cases k with
    | zero =>
      have hEq : edges = [] := by simpa [sixCensusFindMatching] using h.symm
      subst edges
      simp [ValidPairList]
    | succ k =>
    cases vertices with
    | nil => simp [sixCensusFindMatching] at h
    | cons x rest =>
      let candidates := rest.filter fun y => x != y && edge x y
      let look (y : SixFibreLabel) :=
        (sixCensusFindMatching edge fuel k (rest.erase y)).map fun tail => (x,y) :: tail
      have hStep : (candidates.findSome? look).orElse
          (fun _ => sixCensusFindMatching edge fuel (k+1) rest) = some edges := by
        by_cases hl : rest.length < 2*k+1
        · simp [sixCensusFindMatching,hl] at h
        · simpa [sixCensusFindMatching,hl,candidates,look] using h
      have hRest := (List.nodup_cons.mp hN).2
      cases hFind : candidates.findSome? look with
      | none =>
        have hNext : sixCensusFindMatching edge fuel (k+1) rest = some edges :=
          by simpa [hFind] using hStep
        obtain ⟨hLen,hMem,hDis⟩ := ih _ _ _ hRest hNext
        exact ⟨hLen,fun p hp => ⟨List.mem_cons_of_mem _ (hMem p hp).1,
          List.mem_cons_of_mem _ (hMem p hp).2.1,(hMem p hp).2.2⟩,hDis⟩
      | some found =>
        have hEq : found = edges := by simpa [hFind] using hStep
        subst found
        obtain ⟨before,y,after,hyList,hLook,_⟩ := List.findSome?_eq_some_iff.mp hFind
        have hy : y ∈ candidates := by rw [hyList]; simp
        have hy' := List.mem_filter.mp hy
        have hxy : x ≠ y := by
          intro hxy
          simpa [hxy] using hy'.2
        have hAnti : pair x.1 y.1 ≠ 0 := he _ _ (by simpa using (Bool.and_eq_true_iff.mp hy'.2).2)
        cases hTail : sixCensusFindMatching edge fuel k (rest.erase y) with
        | none => simp [look,hTail] at hLook
        | some tail =>
          have hEdges : edges = (x,y) :: tail := by simpa [look,hTail] using hLook.symm
          subst edges
          have hErase := hRest.erase y
          obtain ⟨hLen,hMem,hDis⟩ := ih _ _ _ hErase hTail
          refine ⟨by simp [hLen],?_,?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨by simp,List.mem_cons_of_mem _ hy'.1,hAnti⟩
            · exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_erase (hMem p hp).1),
                List.mem_cons_of_mem _ (List.mem_of_mem_erase (hMem p hp).2.1),
                (hMem p hp).2.2⟩
          · have hNone (z : SixFibreLabel) (hz : z ∉ rest.erase y) :
                z ∉ tail.flatMap (fun p => [p.1,p.2]) := by
              intro hh
              obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hh
              rcases (show z = p.1 ∨ z = p.2 from by simpa using hm) with rfl | rfl
              · exact hz (hMem p hp).1
              · exact hz (hMem p hp).2.1
            have hx : x ∉ rest.erase y := fun hx => (List.nodup_cons.mp hN).1 (List.mem_of_mem_erase hx)
            have hy' : y ∉ rest.erase y := hRest.not_mem_erase
            simp [List.nodup_cons,hxy,hDis,hNone _ hx,hNone _ hy']

private theorem validPairList_has_embedding
    (pair : SixVector → SixVector → ZMod 2) (vertices : List SixFibreLabel) (k : ℕ)
    (edges : List (SixFibreLabel × SixFibreLabel)) (h : ValidPairList pair vertices k edges) :
    ∃ e : Fin k × Bool ↪ SixFibreLabel, (∀ t, e t ∈ vertices) ∧
      (∀ t, e t ∈ edges.flatMap (fun p => [p.1,p.2])) ∧
      ∀ i, pair (e (i,false)).1 (e (i,true)).1 ≠ 0 := by
  classical
  induction k generalizing edges with
  | zero =>
    let e : Fin 0 × Bool ↪ SixFibreLabel := ⟨fun t => Fin.elim0 t.1,fun t _ _ => Fin.elim0 t.1⟩
    exact ⟨e,fun t => Fin.elim0 t.1,fun t => Fin.elim0 t.1,fun i => Fin.elim0 i⟩
  | succ k ih =>
    cases edges with
    | nil => simp [ValidPairList] at h
    | cons edge tail =>
      obtain ⟨hlen,hMem,hN⟩ := h
      have hh : (edge.1 :: edge.2 :: tail.flatMap (fun p => [p.1,p.2])).Nodup := by
        simpa only [List.flatMap_cons,List.cons_append,List.nil_append] using hN
      have hHead := List.nodup_cons.mp hh
      have hSecond := List.nodup_cons.mp hHead.2
      have hTail : ValidPairList pair vertices k tail := by
        exact ⟨Nat.succ_inj.mp hlen,fun p hp => hMem p (List.mem_cons_of_mem _ hp),hSecond.2⟩
      have hEdge := hMem edge (List.mem_cons_self)
      have hFirst : edge.1 ∉ tail.flatMap (fun p => [p.1,p.2]) := fun h => hHead.1 (List.mem_cons_of_mem _ h)
      have hNe : edge.1 ≠ edge.2 := fun he => hHead.1 (he.symm ▸ List.mem_cons_self)
      obtain ⟨f,hf,hHas,hPair⟩ := ih tail hTail
      let g (t : Fin (k+1) × Bool) : SixFibreLabel :=
        Fin.cases (if t.2 then edge.2 else edge.1) (fun i => f (i,t.2)) t.1
      have hg : Function.Injective g := by
        rintro ⟨i,b⟩ ⟨j,c⟩ h
        revert b c
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro b c h
            cases b <;> cases c <;> simp_all [g]
          · intro b c h
            cases b
            · exact (hFirst ((show edge.1 = f (j,c) from h).symm ▸ hHas (j,c))).elim
            · exact (hSecond.1 ((show edge.2 = f (j,c) from h).symm ▸ hHas (j,c))).elim
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro b c h
            cases c
            · exact (hFirst ((show f (i,b) = edge.1 from h) ▸ hHas (i,b))).elim
            · exact (hSecond.1 ((show f (i,b) = edge.2 from h) ▸ hHas (i,b))).elim
          · intro b c h
            exact congrArg (fun q : Fin k × Bool => (q.1.succ,q.2)) (f.injective h)
      refine ⟨⟨g,hg⟩,?_,?_,?_⟩
      · rintro ⟨i,b⟩
        refine Fin.cases ?_ (fun j => hf (j,b)) i
        cases b
        · exact hEdge.1
        · exact hEdge.2.1
      · rintro ⟨i,b⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · cases b <;> simp [g]
        · simpa [g] using (Or.inr (Or.inr (hHas (j,b))) :
            f (j,b) = edge.1 ∨ f (j,b) = edge.2 ∨ f (j,b) ∈ tail.flatMap (fun p => [p.1,p.2]))
      · exact fun i => Fin.cases hEdge.2.2 hPair i

/-- True means the intrinsic search found five disjoint graph edges.
The vertex list must be duplicate free, as with the ordered census input. -/
def sixCensusMatchingPrune (edge : SixFibreLabel → SixFibreLabel → Bool)
    (vertices : List SixFibreLabel) : Bool :=
  (sixCensusFindMatching edge vertices.length 5 vertices).isSome

theorem sixCensusFindMatching_sound
    (pair : SixVector → SixVector → ZMod 2) (edge : SixFibreLabel → SixFibreLabel → Bool)
    (he : ∀ x y, edge x y = true → pair x.1 y.1 ≠ 0)
    (fuel k : ℕ) (vertices : List SixFibreLabel) (edges : List (SixFibreLabel × SixFibreLabel))
    (hN : vertices.Nodup) (h : sixCensusFindMatching edge fuel k vertices = some edges) :
    ∃ e : Fin k × Bool ↪ SixFibreLabel, (∀ t, e t ∈ vertices) ∧
      ∀ i, pair (e (i,false)).1 (e (i,true)).1 ≠ 0 := by
  obtain ⟨f,hf,_,hPair⟩ := validPairList_has_embedding pair vertices k edges
    (findMatching_sound pair edge he _ _ _ _ hN h)
  exact ⟨f,hf,hPair⟩

theorem sixCensusMatchingPrune_sound
    (pair : SixVector → SixVector → ZMod 2) (edge : SixFibreLabel → SixFibreLabel → Bool)
    (he : ∀ x y, edge x y = true → pair x.1 y.1 ≠ 0)
    (vertices : List SixFibreLabel) (hN : vertices.Nodup)
    (h : sixCensusMatchingPrune edge vertices = true) :
    RankSixHasFivePairs pair vertices.toFinset := by
  classical
  unfold sixCensusMatchingPrune at h
  cases hFind : sixCensusFindMatching edge vertices.length 5 vertices with
  | none => simp [hFind] at h
  | some edges =>
    obtain ⟨f,hf,hPair⟩ := sixCensusFindMatching_sound pair edge he _ _ _ _ hN hFind
    exact ⟨f,fun i => List.mem_toFinset.mpr (hf i),hPair⟩

private def allSixFibreLabels : List SixFibreLabel :=
  (List.finRange 128).map decodeSixCensusLabel

private theorem allSixFibreLabels_nodup : allSixFibreLabels.Nodup :=
  (List.nodup_finRange _).map sixCensusLabelEquiv.injective

/-- Partition input into deterministic numeric label order before
checking a prefix for a five-pair matching. -/
def sixCensusIntrinsicPrune (pair : SixVector → SixVector → ZMod 2)
    (T : Finset SixFibreLabel) : Bool :=
  sixCensusMatchingPrune (fun x y => decide (pair x.1 y.1 ≠ 0))
    (allSixFibreLabels.filter (fun p => decide (p ∈ T)))

theorem sixCensusIntrinsicPrune_sound (pair : SixVector → SixVector → ZMod 2)
    (T : Finset SixFibreLabel) (h : sixCensusIntrinsicPrune pair T = true) :
    RankSixHasFivePairs pair T := by
  let vertices := allSixFibreLabels.filter (fun p => decide (p ∈ T))
  have he : ∀ x y : SixFibreLabel,
      decide (pair x.1 y.1 ≠ 0) = true → pair x.1 y.1 ≠ 0 :=
    fun _ _ hh => of_decide_eq_true hh
  have hn : vertices.Nodup := allSixFibreLabels_nodup.filter _
  have hsub : vertices.toFinset ⊆ T := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
  exact rankSixHasFivePairs_mono pair hsub
    (sixCensusMatchingPrune_sound pair _ he vertices hn h)

end PauliTomography

#print axioms PauliTomography.sixCensusMatchingPrune_sound
#print axioms PauliTomography.sixCensusIntrinsicPrune_sound
