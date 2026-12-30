import TwelveOmissionCandidate

open Finset

namespace PauliTomography

abbrev SixVector := Fin 6 → ZMod 2
abbrev SixFibreLabel := SixVector × ZMod 2

def sixUnit (i : Fin 6) : SixVector := Pi.single i 1

def sixDot (u x : SixVector) : ZMod 2 := ∑ i, u i * x i

def sixMatchingFour (pairing : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel) : Prop :=
  ∃ e : Fin 4 × Bool ↪ SixFibreLabel, (∀ i, e i ∈ T) ∧
    ∀ i, pairing (e (i,false)).1 (e (i,true)).1 ≠ 0

noncomputable def selectedSixDirections (T : Finset SixFibreLabel) (u : SixVector) : Finset SixVector := by
  classical
  exact (T.filter (fun q => q.1 ≠ 0 ∧ q.2 = sixDot u q.1)).image Prod.fst

theorem dot_unit (u : SixVector) (i : Fin 6) : sixDot u (sixUnit i) = u i := by
  classical
  unfold sixDot sixUnit
  simp [Pi.single_apply]

theorem dot_flip (u x : SixVector) (i : Fin 6) :
    sixDot (u + sixUnit i) x = sixDot u x + x i := by
  unfold sixDot
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [sixUnit,Pi.single_apply]

theorem unit_nonzero (i : Fin 6) : sixUnit i ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [sixUnit] at he

theorem unit_injective : Function.Injective sixUnit := by decide

theorem complete_twins_of_satellite {T : Finset SixFibreLabel}
    (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i, base i) ∈ T)
    (i : Fin 6) (extra : SixFibreLabel) (he : extra ∈ T)
    (hc : extra.1 = sixUnit i) (hn : extra.2 ≠ base i) :
    ∀ s : ZMod 2, (sixUnit i,s) ∈ T := by
  intro s
  by_cases hs : s = base i
  · simpa [hs] using hbase i
  · have hbit : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b := by decide
    have hs' := hbit s extra.2 (base i) hs hn
    exact (Prod.ext hc hs'.symm : extra = (sixUnit i,s)) ▸ he

private theorem four_matching_of_doubled_edge
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel)
    (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i, base i) ∈ T)
    (e : Fin 3 × Bool ≃ Fin 6) (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (j : Fin 3)
    (hleft : ∀ s : ZMod 2, (sixUnit (e (j,false)),s) ∈ T)
    (hright : ∀ s : ZMod 2, (sixUnit (e (j,true)),s) ∈ T) :
    sixMatchingFour B T := by
  classical
  let f (u : Fin 4 × Bool) : SixFibreLabel :=
    if h : u.1.val < 3 then (sixUnit (e (⟨u.1.val,h⟩,u.2)),base (e (⟨u.1.val,h⟩,u.2)))
    else (sixUnit (e (j,u.2)),base (e (j,u.2)) + 1)
  have hbit : ∀ s : ZMod 2, s ≠ s + 1 := by decide
  have hf : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨k,t⟩ h
    by_cases hi : i.val < 3
    · by_cases hk : k.val < 3
      · have h' : (⟨i.val,hi⟩,s) = ((⟨k.val,hk⟩ : Fin 3),t) := by
          apply e.injective
          apply unit_injective
          simpa [f,hi,hk] using congrArg Prod.fst h
        have hst : s = t := congrArg (fun v : Fin 3 × Bool => v.2) h'
        exact Prod.ext (Fin.ext (congrArg (fun v : Fin 3 × Bool => v.1.val) h')) hst
      · exfalso
        have h' : e (⟨i.val,hi⟩,s) = e (j,t) := by
          apply unit_injective
          simpa [f,hi,hk] using congrArg Prod.fst h
        have hs : base (e (⟨i.val,hi⟩,s)) = base (e (j,t)) + 1 := by
          simpa [f,hi,hk] using congrArg Prod.snd h
        rw [h'] at hs
        exact hbit _ hs
    · by_cases hk : k.val < 3
      · exfalso
        have h' : e (j,s) = e (⟨k.val,hk⟩,t) := by
          apply unit_injective
          simpa [f,hi,hk] using congrArg Prod.fst h
        have hs : base (e (j,s)) + 1 = base (e (⟨k.val,hk⟩,t)) := by
          simpa [f,hi,hk] using congrArg Prod.snd h
        rw [h'] at hs
        exact hbit _ hs.symm
      · have h' : (j,s) = (j,t) := by
          apply e.injective
          apply unit_injective
          simpa [f,hi,hk] using congrArg Prod.fst h
        have hst : s = t := congrArg (fun v : Fin 3 × Bool => v.2) h'
        have hik : i = k := Fin.ext (by omega)
        exact Prod.ext hik hst
  refine ⟨⟨f,hf⟩, ?_, ?_⟩
  · rintro ⟨i,s⟩
    by_cases hi : i.val < 3
    · simpa [f,hi] using hbase (e (⟨i.val,hi⟩,s))
    · cases s
      · simpa [f,hi] using hleft (base (e (j,false)) + 1)
      · simpa [f,hi] using hright (base (e (j,true)) + 1)
  · intro i
    by_cases h : i.val < 3
    · simpa [f,h] using he (⟨i.val,h⟩ : Fin 3)
    · simpa [f,h] using he j

private theorem sum_supports_bound
    (x : Fin 5 → SixVector)
    (hunique : ∀ i : Fin 6, ∀ j k : Fin 5, x j i = 1 → x k i = 1 → j = k) :
    (∑ j : Fin 5, (Finset.univ.filter (fun i : Fin 6 => x j i = 1)).card) ≤ 6 := by
  classical
  let w (j : Fin 5) (i : Fin 6) : ℕ := if x j i = 1 then 1 else 0
  have hcard (j : Fin 5) : (Finset.univ.filter (fun i : Fin 6 => x j i = 1)).card = ∑ i, w j i := by
    unfold w
    rw [← Finset.sum_filter]
    simp
  simp_rw [hcard]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin 6, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ∃ j : Fin 5, x j i = 1
      · obtain ⟨j,hj⟩ := h
        rw [Finset.sum_eq_single j]
        · simp [w,hj]
        · intro k _ hk
          exact ite_eq_right (fun he => hk (hunique i k j he hj))
        · simp
      · have h' (j : Fin 5) : x j i ≠ 1 := fun he => h ⟨j,he⟩
        simp [w,h']
    _ = 6 := by decide

private theorem support_singleton_unit (x : SixVector) (i : Fin 6)
    (h : Finset.univ.filter (fun k : Fin 6 => x k = 1) = {i}) :
    x = sixUnit i := by
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  funext j
  by_cases hj : j = i
  · subst j
    have hi : i ∈ Finset.univ.filter (fun k : Fin 6 => x k = 1) := h ▸ Finset.mem_singleton_self i
    simpa [sixUnit] using (Finset.mem_filter.mp hi).2
  · have hi : j ∉ Finset.univ.filter (fun k : Fin 6 => x k = 1) := by rw [h]; simpa using hj
    have hn : x j ≠ 1 := fun he => hi (Finset.mem_filter.mpr ⟨mem_univ j,he⟩)
    simpa [sixUnit,Pi.single_apply,hj] using (hb (x j)).resolve_right hn

theorem has_overlap_or_four_matching
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel)
    (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i, base i) ∈ T)
    (e : Fin 3 × Bool ≃ Fin 6) (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (x : Fin 5 → SixFibreLabel) (hx : ∀ j, x j ∈ T)
    (hnonzero : ∀ j, (x j).1 ≠ 0)
    (hen : ∀ j i, x j ≠ (sixUnit i,base i)) :
    (∃ i : Fin 6, ∃ j k : Fin 5, j ≠ k ∧ (x j).1 i = 1 ∧ (x k).1 i = 1) ∨
      sixMatchingFour B T := by
  classical
  by_cases h : ∃ i : Fin 6, ∃ j k : Fin 5, j ≠ k ∧ (x j).1 i = 1 ∧ (x k).1 i = 1
  · exact Or.inl h
  right
  have hunique (i : Fin 6) (j k : Fin 5)
      (hj : (x j).1 i = 1) (hk : (x k).1 i = 1) : j = k := by
    by_contra hne
    exact h ⟨i,j,k,hne,hj,hk⟩
  let S (j : Fin 5) := Finset.univ.filter (fun i : Fin 6 => (x j).1 i = 1)
  have hbound : (∑ j, (S j).card) ≤ 6 := sum_supports_bound (fun j => (x j).1) hunique
  have hs (j : Fin 5) : 1 ≤ (S j).card := by
    have hb : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    have hex : ∃ i, (x j).1 i = 1 := by
      by_contra! h
      apply hnonzero j
      funext i
      exact (hb _).resolve_right (h i)
    obtain ⟨i,hi⟩ := hex
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  let J := Finset.univ.filter (fun j : Fin 5 => (S j).card = 1)
  have hcardJ : 4 ≤ J.card := by
    have hk (j : Fin 5) : 2 - (if j ∈ J then 1 else 0) ≤ (S j).card := by
      by_cases h : j ∈ J
      · simp [h,hs j]
      · have hne : (S j).card ≠ 1 := fun he => h (Finset.mem_filter.mpr ⟨mem_univ j,he⟩)
        simp only [ite_eq_right h, Nat.sub_zero]
        have hj := hs j
        omega
    have hsum (j : Fin 5) : 2 ≤ (S j).card + (if j ∈ J then 1 else 0) := by
      have hkj := hk j
      omega
    have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun j _ => hsum j)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at htotal
    simp at htotal
    omega
  have hsingle (j : J) : ∃ i : Fin 6, S j = {i} := Finset.card_eq_one.mp (Finset.mem_filter.mp j.property).2
  choose v hv using hsingle
  have hvone (j : J) : (x j).1 (v j) = 1 := by
    have hm : v j ∈ S j := (hv j).symm ▸ Finset.mem_singleton_self (v j)
    exact (Finset.mem_filter.mp hm).2
  have hinj : Function.Injective v := by
    intro j k h
    apply Subtype.ext
    exact hunique (v j) j k (hvone j) (h.symm ▸ hvone k)
  let I : Finset (Fin 6) := Finset.univ.image v
  have hI : 4 ≤ I.card := by
    unfold I
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact hcardJ
  have hj : ∃ j : Fin 3, e (j,false) ∈ I ∧ e (j,true) ∈ I := by
    by_contra! hnone
    let slot (i : I) : Fin 3 := (e.symm i.val).1
    have hi : Function.Injective slot := by
      intro i j hs
      rcases hia : e.symm i.val with ⟨a,u⟩
      rcases hjb : e.symm j.val with ⟨b,v'⟩
      have ha : e (a,u) = i.val := by
        rw [← hia, e.apply_symm_apply]
      have hb : e (b,v') = j.val := by
        rw [← hjb, e.apply_symm_apply]
      have hab : a = b := by simpa only [slot,hia,hjb] using hs
      subst b
      have hui : e (a,u) ∈ I := ha ▸ i.property
      have hvj : e (a,v') ∈ I := hb ▸ j.property
      have huv : u = v' := by
        cases u <;> cases v'
        · rfl
        · exact ((hnone a hui) hvj).elim
        · exact ((hnone a hvj) hui).elim
        · rfl
      subst v'
      exact Subtype.ext (ha.symm.trans hb)
    have hm := Fintype.card_le_of_injective slot hi
    rw [Fintype.card_coe,Fintype.card_fin] at hm
    omega
  obtain ⟨j,hj₀,hj₁⟩ := hj
  have ht (i : Fin 6) (hi : i ∈ I) : ∀ s, (sixUnit i,s) ∈ T := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    have hun := support_singleton_unit _ _ (hv k)
    have hn : (x k).2 ≠ base (v k) := fun h => hen k (v k) (Prod.ext hun h)
    exact complete_twins_of_satellite base hbase (v k) (x k) (hx k) hun hn
  exact four_matching_of_doubled_edge B T base hbase e he j (ht _ hj₀) (ht _ hj₁)

/-- With one central omitted label and a six-label matching basis among
twelve omissions, some linear central frequency selects at most four
nonzero active directions. -/
theorem exists_small_rank_six_aggregate
    (B : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel)
    (hcard : T.card = 12) (hC : ((0,1) : SixFibreLabel) ∈ T)
    (base : Fin 6 → ZMod 2) (hbase : ∀ i, (sixUnit i,base i) ∈ T)
    (e : Fin 3 × Bool ≃ Fin 6) (he : ∀ i, B (sixUnit (e (i,false))) (sixUnit (e (i,true))) ≠ 0)
    (hNo : ¬ sixMatchingFour B T) :
    ∃ z : SixVector, (selectedSixDirections T z).card ≤ 4 := by
  classical
  let core (i : Fin 6) : SixFibreLabel := (sixUnit i,base i)
  let C := Finset.univ.image core
  have hcoreinj : Function.Injective core := fun a b h => unit_injective (congrArg Prod.fst h)
  have hCsize : C.card = 6 := by
    unfold C
    rw [Finset.card_image_of_injective _ hcoreinj,Finset.card_univ,Fintype.card_fin]
  have hcent : ((0,1) : SixFibreLabel) ∉ C := by
    intro hc
    obtain ⟨i,_,hei⟩ := Finset.mem_image.mp hc
    exact unit_nonzero i (congrArg Prod.fst hei)
  have hCB : insert ((0,1) : SixFibreLabel) C ⊆ T := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hC
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hbase i
  let F := T \ insert ((0,1) : SixFibreLabel) C
  have hF : F.card = 5 := by
    unfold F
    rw [Finset.card_sdiff_of_subset hCB,hcard,Finset.card_insert_of_notMem hcent,hCsize]
  let x : Fin 5 ≃ F := (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hF]) : Fin 5 ≃ F)
  let u (i : Fin 6) := base i + 1
  have hu (i : Fin 6) : sixDot u (sixUnit i) ≠ base i := by
    rw [dot_unit]
    have hb : ∀ s : ZMod 2, s+1 ≠ s := by decide
    exact hb _
  let sat (z : SixVector) := T.filter (fun q => q.1 ≠ 0 ∧ q.2 = sixDot z q.1)
  have hsize (z : SixVector) : (selectedSixDirections T z).card ≤ (sat z).card :=
    Finset.card_image_le
  have hinc : sat u ⊆ F := by
    intro q hq
    obtain ⟨hqT,hq0,hq'⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_sdiff.mpr ⟨hqT,?_⟩
    intro hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hq0 rfl
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
      exact hu i hq'.symm
  by_cases hsmall : (sat u).card ≤ 4
  · exact ⟨u,(hsize u).trans hsmall⟩
  have heq : sat u = F := Finset.eq_of_subset_of_card_le hinc (by omega)
  have hx (j : Fin 5) : (x j).val ∈ T := (Finset.mem_sdiff.mp (x j).property).1
  have hx0 (j : Fin 5) : (x j).val.1 ≠ 0 :=
    (Finset.mem_filter.mp (show (x j).val ∈ sat u by rw [heq]; exact (x j).property)).2.1
  have hxe (j : Fin 5) (i : Fin 6) : (x j).val ≠ core i := by
    intro he
    exact (Finset.mem_sdiff.mp (x j).property).2
      (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ i,rfl⟩))
  obtain ⟨i,j,k,hjk,hji,hki⟩ := (has_overlap_or_four_matching B T base hbase e he
    (fun j => (x j).val) hx hx0 hxe).resolve_right hNo
  let z := u + sixUnit i
  let R := insert (core i) ((F.erase (x j).val).erase (x k).val)
  have hinj : (x j).val ≠ (x k).val := fun he => hjk (x.injective (Subtype.ext he))
  have hrCard : R.card ≤ 4 := by
    have hjF := (x j).property
    have hkF := (x k).property
    have hk' : (x k).val ∈ F.erase (x j).val := Finset.mem_erase.mpr ⟨Ne.symm hinj,hkF⟩
    have h₀ := Finset.card_insert_le (core i) ((F.erase (x j).val).erase (x k).val)
    rw [Finset.card_erase_of_mem hk',Finset.card_erase_of_mem hjF,hF] at h₀
    exact h₀
  have hsub : sat z ⊆ R := by
    intro a ha
    obtain ⟨haT,ha0,haEq⟩ := Finset.mem_filter.mp ha
    by_cases haF : a ∈ F
    · apply Finset.mem_insert_of_mem
      have haOld := (Finset.mem_filter.mp (show a ∈ sat u by rwa [heq])).2.2
      have haFlip : a.1 i = 0 := by
        change a.2 = sixDot (u + sixUnit i) a.1 at haEq
        rw [dot_flip, ← haOld] at haEq
        exact add_left_cancel (haEq.symm.trans (add_zero a.2).symm)
      have hnJ : a ≠ (x j).val := fun h => by rw [h,hji] at haFlip; exact one_ne_zero haFlip
      have hnK : a ≠ (x k).val := fun h => by rw [h,hki] at haFlip; exact one_ne_zero haFlip
      exact Finset.mem_erase.mpr ⟨hnK, Finset.mem_erase.mpr ⟨hnJ,haF⟩⟩
    · have haC : a ∈ insert ((0,1) : SixFibreLabel) C := by
        by_contra h
        exact haF (Finset.mem_sdiff.mpr ⟨haT,h⟩)
      rcases Finset.mem_insert.mp haC with rfl | haC
      · exact (ha0 rfl).elim
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp haC
        by_contra h
        have hv : v ≠ i := fun he => h (Finset.mem_insert.mpr (Or.inl (by rw [he])))
        have hu' : sixDot z (sixUnit v) = sixDot u (sixUnit v) := by
          rw [dot_flip]
          simp [sixUnit,Ne.symm hv]
        exact hu v (hu'.symm.trans haEq.symm)
  exact ⟨z,(hsize z).trans ((Finset.card_le_card hsub).trans hrCard)⟩

end PauliTomography

#print axioms PauliTomography.exists_small_rank_six_aggregate
