import RankSixPhysicalFrequency
import Mathlib.Data.Fintype.Pigeonhole

open Finset

namespace PauliTomography

abbrev LagrangianBits := Fin 3 → ZMod 2
abbrev LagrangianLabel := LagrangianBits × ZMod 2
private abbrev LabelCode := Fin 8 × Fin 2

private def codeVector (i : Fin 8) : LagrangianBits :=
  fun k => if i.val.testBit k.val then 1 else 0

private def codeToLabel (a : LabelCode) : LagrangianLabel :=
  (codeVector a.1, if a.2 = 0 then 0 else 1)

private theorem codeToLabel_bijective : Function.Bijective codeToLabel := by decide

def lagrangianDot (x y : LagrangianBits) : ZMod 2 := ∑ i, x i * y i

private def decodedPositions : List LabelCode :=
  ((List.finRange 16).drop 2).map (fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩))

private def codeSelections {α : Type*} (n : ℕ) (xs : List α) : List (List α) :=
  match n,xs with
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,x::xs => (codeSelections k xs).map (x :: ·) ++ codeSelections (k+1) xs

private theorem mem_codeSelections {α : Type*} {n : ℕ} {xs ys : List α}
    (hys : ys.Sublist xs) (hlen : ys.length = n) : ys ∈ codeSelections n xs := by
  induction hys generalizing n with
  | slnil =>
    subst n
    simp [codeSelections]
  | cons a h ih =>
    cases n with
    | zero =>
      simp [codeSelections,List.length_eq_zero_iff.mp hlen]
    | succ k =>
      exact List.mem_append.mpr (Or.inr (ih hlen))
  | cons_cons a h ih =>
    cases n with
    | zero => simp at hlen
    | succ k =>
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih (by simpa using hlen),rfl⟩))

private def codeSelected (s : List LabelCode) (q : Fin 8) : List LabelCode :=
  s.filter fun a => decide (lagrangianDot (codeVector q) (codeVector a.1) = (codeToLabel a).2)

private def codeGood (s : List LabelCode) (q : Fin 8) : Bool :=
  let chosen := codeSelected s q
  decide (chosen.length < 4 ∨ (chosen.length = 4 ∧
    ∃ i : Fin 3, (∑ a ∈ chosen.toFinset, (codeVector a.1) i) ≠ 0))

private def codeComplete (s : List LabelCode) : List (Fin 8) :=
  (List.finRange 8).filter fun i => decide ((i,0) ∈ s ∧ (i,1) ∈ s)

private def codeHasCompleteQuartet (s : List LabelCode) : Bool :=
  ((codeSelections 4 (codeComplete s)).any fun t =>
    decide (∀ i : Fin 3, (∑ a ∈ t.toFinset, codeVector a i) = 0))

private def closedFrequencyCheck : Bool :=
  (codeSelections 9 decodedPositions).all fun s =>
    (List.finRange 8).any (codeGood s) || codeHasCompleteQuartet s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem closedFrequencyCheck_true : closedFrequencyCheck = true := by decide

private theorem positions_membership (x : LabelCode) :
    x ∈ decodedPositions ↔ x.1 ≠ 0 := by
  exact (show ∀ x : LabelCode, x ∈ decodedPositions ↔ x.1 ≠ 0 by decide) x

private theorem positions_nodup : decodedPositions.Nodup := by decide

private theorem extract_frequency_mask (s : Finset LagrangianLabel)
    (hcard : s.card = 9) (hzero : ∀ a ∈ s, a.1 ≠ 0) :
    ∃ t ∈ codeSelections 9 decodedPositions,
      t.Nodup ∧ t.toFinset.image codeToLabel = s := by
  classical
  let codeEquiv := Equiv.ofBijective codeToLabel codeToLabel_bijective
  let u := s.image codeEquiv.symm
  have hu : u.card = 9 := by
    rw [Finset.card_image_of_injective _ codeEquiv.symm.injective,hcard]
  let t := decodedPositions.filter fun a => decide (a ∈ u)
  have ht : t.toFinset = u := by
    ext a
    rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    refine and_iff_right_of_imp fun ha => ?_
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    apply (positions_membership _).mpr
    intro he
    have hn : ∀ x : LabelCode, x.1 = 0 → (codeToLabel x).1 = 0 := by decide
    exact hzero v hv (by simpa only [codeEquiv,Equiv.ofBijective_apply_symm_apply] using hn (codeEquiv.symm v) he)
  have hnodup : t.Nodup := positions_nodup.filter _
  have hlen : t.length = 9 := by rw [← List.toFinset_card_of_nodup hnodup,ht,hu]
  have hh := mem_codeSelections (List.filter_sublist (p := fun a => decide (a ∈ u)) (l := decodedPositions)) hlen
  refine ⟨t,hh,hnodup,?_⟩
  rw [ht,Finset.image_image]
  calc
    s.image (codeToLabel ∘ codeEquiv.symm) = s.image id := by
      apply Finset.image_congr
      intro v _
      exact codeEquiv.apply_symm_apply v
    _ = s := Finset.image_id

private theorem codeVector_nonzero (i : Fin 8) : codeVector i ≠ 0 ↔ i ≠ 0 := by
  exact (show ∀ i : Fin 8, codeVector i ≠ 0 ↔ i ≠ 0 by decide) i

private theorem codeVector_injective : Function.Injective codeVector := by decide

private theorem codeSelections_sound {α : Type*} {n : ℕ} {xs ys : List α}
    (h : ys ∈ codeSelections n xs) : ys.Sublist xs ∧ ys.length = n := by
  induction xs generalizing ys n with
  | nil =>
    cases n <;> simp [codeSelections] at h
    subst ys
    simp
  | cons a xs ih =>
    cases n with
    | zero =>
      simp [codeSelections] at h
      subst ys
      simp
    | succ k =>
      rcases List.mem_append.mp h with hm | hm
      · obtain ⟨ys',hy,rfl⟩ := List.mem_map.mp hm
        obtain ⟨hs,hl⟩ := ih hy
        exact ⟨hs.cons_cons a,by simp [hl]⟩
      · obtain ⟨hs,hl⟩ := ih hm
        exact ⟨hs.cons a,hl⟩

def selectedLagrangianLabels (s : Finset LagrangianLabel) (z : LagrangianBits) :
    Finset LagrangianLabel := s.filter fun a => lagrangianDot z a.1 = a.2

private theorem selected_code_image (s : Finset LagrangianLabel) (t : List LabelCode)
    (ht : t.toFinset.image codeToLabel = s) (q : Fin 8) :
    (codeSelected t q).toFinset.image codeToLabel = selectedLagrangianLabels s (codeVector q) := by
  classical
  ext a
  simp only [codeSelected,selectedLagrangianLabels,Finset.mem_image,List.mem_toFinset,
    List.mem_filter,decide_eq_true_eq,Finset.mem_filter,← ht]
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,he⟩
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    exact ⟨x,⟨hx,he⟩,rfl⟩

private theorem good_from_code (s : Finset LagrangianLabel) (t : List LabelCode)
    (ht : t.toFinset.image codeToLabel = s) (hnodup : t.Nodup) (q : Fin 8)
    (hg : codeGood t q = true) :
    let T := selectedLagrangianLabels s (codeVector q)
    T.card ≤ 4 ∧ (T.card < 4 ∨ (∑ a ∈ T, a.1) ≠ 0) := by
  classical
  let T := selectedLagrangianLabels s (codeVector q)
  let u := codeSelected t q
  have hU : u.Nodup := hnodup.filter _
  have hImage : u.toFinset.image codeToLabel = T := selected_code_image s t ht q
  have hCard : T.card = u.length := by
    rw [← hImage,Finset.card_image_of_injective _ codeToLabel_bijective.1,List.toFinset_card_of_nodup hU]
  change T.card ≤ 4 ∧ (T.card < 4 ∨ (∑ a ∈ T, a.1) ≠ 0)
  change decide (u.length < 4 ∨ (u.length = 4 ∧
    ∃ i : Fin 3, (∑ a ∈ u.toFinset, (codeVector a.1) i) ≠ 0)) = true at hg
  rcases of_decide_eq_true hg with hsmall | ⟨hfour,i,hi⟩
  · exact ⟨by omega,Or.inl (by omega)⟩
  · refine ⟨by omega,Or.inr (fun h => hi ?_)⟩
    have he := congrFun h i
    rw [Finset.sum_apply,← hImage,Finset.sum_image (fun a _ b _ hab => codeToLabel_bijective.1 hab)] at he
    exact he

private theorem complete_quartet_from_code (s : Finset LagrangianLabel) (t : List LabelCode)
    (ht : t.toFinset.image codeToLabel = s) (hzero : ∀ a ∈ s, a.1 ≠ 0)
    (hc : codeHasCompleteQuartet t = true) :
    ∃ q : Finset LagrangianBits, q.card = 4 ∧ (∑ a ∈ q, a) = 0 ∧
      ∀ a ∈ q, a ≠ 0 ∧ ∀ b, (a,b) ∈ s := by
  classical
  obtain ⟨u,hu,hSum⟩ := List.any_eq_true.mp hc
  obtain ⟨hSub,hFour⟩ := codeSelections_sound hu
  let q : Finset LagrangianBits := u.toFinset.image codeVector
  have hNodup : u.Nodup := hSub.nodup ((List.nodup_finRange _).filter _)
  have hCard : q.card = 4 := by
    rw [show q = u.toFinset.image codeVector from rfl,
      Finset.card_image_of_injective _ codeVector_injective,List.toFinset_card_of_nodup hNodup,hFour]
  refine ⟨q,hCard,?_,?_⟩
  · funext i
    rw [Finset.sum_apply]
    unfold q
    rw [Finset.sum_image (fun a _ b _ hab => codeVector_injective hab)]
    exact (of_decide_eq_true hSum) i
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hPair : (i,0) ∈ t ∧ (i,1) ∈ t := by
      have hi' := hSub.subset ((List.mem_toFinset).mp hi)
      exact of_decide_eq_true ((List.mem_filter.mp hi').2)
    have hS (b : Fin 2) (hb : (i,b) ∈ t) : codeToLabel (i,b) ∈ s :=
      ht ▸ Finset.mem_image.mpr ⟨(i,b),List.mem_toFinset.mpr hb,rfl⟩
    have h0 : (codeVector i,0) ∈ s := hS 0 hPair.1
    have h1 : (codeVector i,1) ∈ s := hS 1 hPair.2
    refine ⟨hzero _ h0,?_⟩
    intro b
    obtain rfl | rfl := (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b
    · exact h0
    · exact h1

/-- A nine-label support in a three-dimensional binary space, excluding
the zero direction, admits a good frequency or a complete affine quartet. -/
theorem three_pair_lagrangian_frequency_or_quartet (s : Finset LagrangianLabel)
    (hcard : s.card = 9) (hzero : ∀ a ∈ s, a.1 ≠ 0) :
    (∃ z, let T := selectedLagrangianLabels s z
      T.card ≤ 4 ∧ (T.card < 4 ∨ (∑ a ∈ T, a.1) ≠ 0)) ∨
    (∃ q : Finset LagrangianBits, q.card = 4 ∧ (∑ a ∈ q, a) = 0 ∧
      ∀ a ∈ q, a ≠ 0 ∧ ∀ b, (a,b) ∈ s) := by
  obtain ⟨t,ht,hn,hImg⟩ := extract_frequency_mask s hcard hzero
  have h := List.all_eq_true.mp closedFrequencyCheck_true t ht
  have hres : (List.finRange 8).any (codeGood t) = true ∨ codeHasCompleteQuartet t = true := by
    simpa only [Bool.or_eq_true_iff] using h
  rcases hres with hg | hc
  · obtain ⟨q,_,hq⟩ := List.any_eq_true.mp hg
    exact Or.inl ⟨codeVector q,good_from_code s t hImg hn q hq⟩
  · exact Or.inr (complete_quartet_from_code s t hImg hzero hc)

end PauliTomography

#print axioms PauliTomography.three_pair_lagrangian_frequency_or_quartet
