import RankSixCensusEncoding

open Finset

namespace PauliTomography

/-- Code (2x+b) packs the central bit (b) below the six active
coordinate bits of (x). -/
def decodeSixCensusLabel (n : Fin 128) : SixFibreLabel :=
  (fun i => if n.val.testBit (i.val + 1) then 1 else 0,
    if n.val.testBit 0 then 1 else 0)

private def encodeSixCensusLabel (q : SixFibreLabel) : Fin 128 :=
  ⟨q.2.val + 2 * (q.1 0).val + 4 * (q.1 1).val + 8 * (q.1 2).val +
    16 * (q.1 3).val + 32 * (q.1 4).val + 64 * (q.1 5).val,by
      have h0 := (q.1 0).val_lt
      have h1 := (q.1 1).val_lt
      have h2 := (q.1 2).val_lt
      have h3 := (q.1 3).val_lt
      have h4 := (q.1 4).val_lt
      have h5 := (q.1 5).val_lt
      have hz := q.2.val_lt
      omega⟩

set_option maxRecDepth 2048 in
private theorem encode_decode_six_census : ∀ n : Fin 128, encodeSixCensusLabel (decodeSixCensusLabel n) = n := by
  decide

set_option maxRecDepth 2048 in
private theorem decode_encode_six_census : ∀ q : SixFibreLabel, decodeSixCensusLabel (encodeSixCensusLabel q) = q := by
  decide

def sixCensusLabelEquiv : Fin 128 ≃ SixFibreLabel where
  toFun := decodeSixCensusLabel
  invFun := encodeSixCensusLabel
  left_inv := encode_decode_six_census
  right_inv := decode_encode_six_census

/-- The fixed basis labels, with the always-omitted nonidentity centre. -/
def sixCensusSeed : Finset SixFibreLabel :=
  insert (0,1) rankSixCoreOmissions

/-- All noncentral candidates except the six fixed zero-bit basis labels. -/
def sixCensusCandidates : List SixFibreLabel :=
  ((List.finRange 128).map decodeSixCensusLabel).filter
    (fun p => decide (p.1 ≠ 0 ∧ p ∉ rankSixCoreOmissions))

theorem mem_sixCensusCandidates (p : SixFibreLabel) :
    p ∈ sixCensusCandidates ↔ p.1 ≠ 0 ∧ p ∉ rankSixCoreOmissions := by
  unfold sixCensusCandidates
  rw [List.mem_filter,decide_eq_true_eq,List.mem_map]
  exact ⟨And.right,fun h => ⟨⟨sixCensusLabelEquiv.symm p,by simp,sixCensusLabelEquiv.apply_symm_apply p⟩,h⟩⟩

theorem sixCensusCandidates_nodup : sixCensusCandidates.Nodup := by
  unfold sixCensusCandidates
  exact ((List.nodup_finRange _).map sixCensusLabelEquiv.injective).filter _

/-- A prefix exclusion states that the chosen labels already have five disjoint
anticommuting pairs. Any super-set retains those same pairs. -/
def RankSixHasFivePairs (pair : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel) : Prop :=
  ∃ f : Fin 5 × Bool ↪ SixFibreLabel, (∀ i, f i ∈ T) ∧
    ∀ i, pair (f (i,false)).1 (f (i,true)).1 ≠ 0

theorem rankSixHasFivePairs_mono (pair : SixVector → SixVector → ZMod 2)
    {T U : Finset SixFibreLabel} (h : T ⊆ U) :
    RankSixHasFivePairs pair T → RankSixHasFivePairs pair U := by
  rintro ⟨f,hf,he⟩
  exact ⟨f,fun i => h (hf i),he⟩

/-- The two branches exclude or include the next candidate. A matching
found at any prefix eliminates all its extensions. -/
def verifySixCensusSearch (prune leaf : Finset SixFibreLabel → Bool)
    (chosen : Finset SixFibreLabel) (need : ℕ) (candidates : List SixFibreLabel) : Bool :=
  if prune chosen then true
  else
    match need, candidates with
    | 0, _ => leaf chosen
    | _ + 1, [] => true
    | n + 1, p :: rest =>
        verifySixCensusSearch prune leaf chosen (n + 1) rest &&
          verifySixCensusSearch prune leaf (insert p chosen) n rest

/-- This separates finite search transport from the choice of checkers.
In particular, any accepted prune must prove a matching in the prefix
itself, and any accepted leaf must prove its stated proposition. -/
theorem verifySixCensusSearch_sound
    (pair : SixVector → SixVector → ZMod 2) (P : Finset SixFibreLabel → Prop)
    (prune leaf : Finset SixFibreLabel → Bool)
    (hPrune : ∀ T, prune T = true → RankSixHasFivePairs pair T)
    (hLeaf : ∀ T, leaf T = true → P T)
    (chosen : Finset SixFibreLabel) (need : ℕ) (candidates : List SixFibreLabel)
    (hCheck : verifySixCensusSearch prune leaf chosen need candidates = true)
    (E : Finset SixFibreLabel) (hE : E.card = need) (hSub : ∀ p ∈ E, p ∈ candidates)
    (hNo : ¬ RankSixHasFivePairs pair (chosen ∪ E)) : P (chosen ∪ E) := by
  classical
  induction candidates generalizing chosen need E with
  | nil =>
    have hprune : prune chosen = false := by
      cases h : prune chosen
      · rfl
      · exact (hNo (rankSixHasFivePairs_mono pair Finset.subset_union_left (hPrune chosen h))).elim
    have hEmpty : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by simpa using hSub p hp)
    subst E
    have hNeed : need = 0 := by simpa using hE.symm
    subst need
    rw [Finset.union_empty]
    exact hLeaf chosen (by simpa [verifySixCensusSearch,hprune] using hCheck)
  | cons p rest ih =>
    have hprune : prune chosen = false := by
      cases h : prune chosen
      · rfl
      · exact (hNo (rankSixHasFivePairs_mono pair Finset.subset_union_left (hPrune chosen h))).elim
    cases need with
    | zero =>
      rw [Finset.card_eq_zero.mp hE,Finset.union_empty]
      exact hLeaf chosen (by simpa [verifySixCensusSearch,hprune] using hCheck)
    | succ n =>
      have h : verifySixCensusSearch prune leaf chosen (n+1) rest = true ∧
          verifySixCensusSearch prune leaf (insert p chosen) n rest = true := by
        simpa [verifySixCensusSearch,hprune] using hCheck
      by_cases hp : p ∈ E
      · have hUnion : insert p chosen ∪ E.erase p = chosen ∪ E := by
          rw [Finset.insert_union,← Finset.union_insert,Finset.insert_erase hp]
        rw [← hUnion] at hNo ⊢
        apply ih (insert p chosen) n h.2 (E.erase p) (by rw [card_erase_of_mem hp,hE]; omega) _ hNo
        intro q hq
        exact (List.mem_cons.mp (hSub q (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1
      · apply ih chosen (n+1) h.1 E hE _ hNo
        intro q hq
        exact (List.mem_cons.mp (hSub q hq)).resolve_left (fun he => hp (he ▸ hq))

end PauliTomography

#print axioms PauliTomography.verifySixCensusSearch_sound
