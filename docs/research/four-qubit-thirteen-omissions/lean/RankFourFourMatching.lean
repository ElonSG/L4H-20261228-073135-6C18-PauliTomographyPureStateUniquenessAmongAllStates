import ActiveSymplecticTransport

open Finset

namespace PauliTomography

def FourFibrePairs (T : Set FibreLabel) : Prop :=
  ∃ e : Fin 4 × Bool ↪ FibreLabel, (∀ u, e u ∈ T) ∧
    ∀ i, activePairing (e (i,false)).1 (e (i,true)).1 ≠ 0

private theorem centralCardTwo : Fintype.card CentralTwo = 4 := by
  simp [CentralTwo]

private theorem pairing_first (x : ActiveFour) : activePairing (activeUnit 0) x = x 1 := by
  simp [activePairing,activeUnit]

private theorem pairing_colours (x y : FibreLabel) (hx : x.1 1 = 0) (hy : y.1 1 = 0)
    (hX : activeColour x ≠ 0) (hY : activeColour y ≠ 0) (hne : activeColour x ≠ activeColour y) :
    activePairing x.1 y.1 ≠ 0 := by
  have h : ∀ a b c d : ZMod 2, (a,b) ≠ 0 → (c,d) ≠ 0 → (a,b) ≠ (c,d) → a*d+b*c ≠ 0 := by decide
  simpa only [activePairing,hx,hy,mul_zero,zero_mul,zero_add] using h _ _ _ _ hX hY hne

private theorem choose_finset_embedding {α : Type*} (s : Finset α) (k : ℕ) (h : k ≤ s.card) :
    ∃ e : Fin k ↪ α, ∀ i, e i ∈ s := by
  obtain ⟨t,ht,htcard⟩ := Finset.exists_subset_card_eq h
  let e : Fin k ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,htcard])
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => ht (e i).property⟩

noncomputable def nearFirst (T : Set FibreLabel) : Finset FibreLabel := by
  classical
  exact univ.filter (fun x => x ∈ T ∧ x.1 1 ≠ 0)

noncomputable def offColour (T : Set FibreLabel) (colour : ZMod 2 × ZMod 2) : Finset FibreLabel := by
  classical
  exact univ.filter (fun x => x ∈ T ∧ x.1 1 = 0 ∧ activeColour x ≠ 0 ∧ activeColour x ≠ colour)

private noncomputable def inColour (T : Set FibreLabel) (colour : ZMod 2 × ZMod 2) : Finset FibreLabel := by
  classical
  exact univ.filter (fun x => x ∈ T ∧ x.1 1 = 0 ∧ activeColour x = colour)

@[simp] theorem mem_nearFirst {T : Set FibreLabel} {x : FibreLabel} :
    x ∈ nearFirst T ↔ x ∈ T ∧ x.1 1 ≠ 0 := by
  classical
  simp [nearFirst]

@[simp] theorem mem_offColour {T : Set FibreLabel} {x : FibreLabel} {c : ZMod 2 × ZMod 2} :
    x ∈ offColour T c ↔ x ∈ T ∧ x.1 1 = 0 ∧ activeColour x ≠ 0 ∧ activeColour x ≠ c := by
  classical
  simp [offColour]

private theorem mem_inColour {T : Set FibreLabel} {x : FibreLabel} {c : ZMod 2 × ZMod 2} :
    x ∈ inColour T c ↔ x ∈ T ∧ x.1 1 = 0 ∧ activeColour x = c := by
  classical
  simp [inColour]

theorem nearFirst_card_le_three {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ FourFibrePairs T) : (nearFirst T).card ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨e,he⟩ := choose_finset_embedding (nearFirst T) 4 (by omega)
  let v : Fin 4 ≃ CentralTwo := Fintype.equivOfCardEq (by rw [Fintype.card_fin,centralCardTwo])
  let f (z : Fin 4 × Bool) := if z.2 then e z.1 else ((activeUnit 0,v z.1) : FibreLabel)
  have hf : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ hij
    cases b <;> cases c
    · have hj : i = j := v.injective (congrArg Prod.snd hij)
      subst j
      rfl
    · exact ((mem_nearFirst.mp (he j)).2 (by simpa [f,activeUnit] using
        (congrArg (fun x : FibreLabel => x.1 1) hij).symm)).elim
    · exact ((mem_nearFirst.mp (he i)).2 (by simpa [f,activeUnit] using
        (congrArg (fun x : FibreLabel => x.1 1) hij))).elim
    · have hj : i = j := e.injective hij
      subst j
      rfl
  apply hNo
  refine ⟨⟨f,hf⟩,?_,fun i => ?_⟩
  · rintro ⟨i,b⟩
    cases b
    · exact complete_first_labels hC (v i)
    · exact (mem_nearFirst.mp (he i)).1
  · change activePairing (activeUnit 0) (e i).1 ≠ 0
    rw [pairing_first]
    exact (mem_nearFirst.mp (he i)).2

private theorem fibre_pairs_extend_neighbours {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (u : FibreLabel) (hu : u ∈ nearFirst T)
    (e : Fin 3 × Bool ↪ FibreLabel) (he : ∀ i, e i ∈ T ∧ (e i).1 1 = 0 ∧ activeColour (e i) ≠ 0)
    (hp : ∀ i, activePairing (e (i,false)).1 (e (i,true)).1 ≠ 0) : FourFibrePairs T := by
  have hn := (mem_nearFirst.mp hu).2
  let x : FibreLabel := (activeUnit 0,0)
  have hx1 : x.1 1 = 0 := by decide
  have hxC : activeColour x = 0 := by decide
  let f (z : Fin 4 × Bool) : FibreLabel :=
    Fin.cases (if z.2 then u else x) (fun i => e (i,z.2)) z.1
  have hf : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        cases b <;> cases c
        · rfl
        · exact (hn ((congrArg (fun q : FibreLabel => q.1 1) hij).symm.trans hx1)).elim
        · exact (hn ((congrArg (fun q : FibreLabel => q.1 1) hij).trans hx1)).elim
        · rfl
      · intro hij
        cases b
        · exact ((he (j,c)).2.2 ((congrArg activeColour hij).symm.trans hxC)).elim
        · exact (hn ((congrArg (fun q : FibreLabel => q.1 1) hij).trans (he (j,c)).2.1)).elim
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        cases c
        · exact ((he (i,b)).2.2 ((congrArg activeColour hij).trans hxC)).elim
        · exact (hn ((congrArg (fun q : FibreLabel => q.1 1) hij).symm.trans (he (i,b)).2.1)).elim
      · intro hij
        have h := e.injective hij
        exact congrArg (fun z : Fin 3 × Bool => (z.1.succ,z.2)) h
  refine ⟨⟨f,hf⟩,?_,?_⟩
  · rintro ⟨i,b⟩
    refine Fin.cases ?_ (fun j => (he (j,b)).1) i
    cases b
    · exact complete_first_labels hC 0
    · exact (mem_nearFirst.mp hu).1
  · intro i
    refine Fin.cases ?_ hp i
    change activePairing (activeUnit 0) u.1 ≠ 0
    rw [pairing_first]
    exact hn

private theorem card_in_colour_of_lt_three {T : Set FibreLabel} (c : ZMod 2 × ZMod 2)
    (h : 2 ≤ (inColour T c).card) :
    ∃ a b : FibreLabel, a ∈ inColour T c ∧ b ∈ inColour T c ∧ a ≠ b := by
  obtain ⟨e,he⟩ := choose_finset_embedding (inColour T c) 2 h
  exact ⟨e 0,e 1,he 0,he 1,fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)⟩

theorem exists_colour_with_at_most_three_other_labels {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ FourFibrePairs T)
    (hne : (nearFirst T).Nonempty) :
    ∃ c : ZMod 2 × ZMod 2, c ≠ 0 ∧ (offColour T c).card ≤ 3 := by
  classical
  let C : Finset (ZMod 2 × ZMod 2) := univ.erase 0
  have hCne : C.Nonempty := ⟨(1,0),by decide⟩
  obtain ⟨c₀,hc₀,hmax⟩ := C.exists_max_image (fun c => (inColour T c).card) hCne
  have hc₀z : c₀ ≠ 0 := (Finset.mem_erase.mp hc₀).1
  refine ⟨c₀,hc₀z,?_⟩
  by_contra! hlarge
  obtain ⟨u,hu⟩ := hne
  apply hNo
  by_cases hthree : 3 ≤ (inColour T c₀).card
  · obtain ⟨a,ha⟩ := choose_finset_embedding (inColour T c₀) 3 hthree
    obtain ⟨b,hb⟩ := choose_finset_embedding (offColour T c₀) 3 (by omega)
    let f (z : Fin 3 × Bool) := if z.2 then b z.1 else a z.1
    have hf : Function.Injective f := by
      rintro ⟨i,v⟩ ⟨j,w⟩ he
      cases v <;> cases w
      · have h : i = j := a.injective he
        subst j
        rfl
      · have h := (congrArg activeColour he).symm.trans (mem_inColour.mp (ha i)).2.2
        exact ((mem_offColour.mp (hb j)).2.2.2 h).elim
      · have h := (congrArg activeColour he).trans (mem_inColour.mp (ha j)).2.2
        exact ((mem_offColour.mp (hb i)).2.2.2 h).elim
      · have h : i = j := b.injective he
        subst j
        rfl
    refine fibre_pairs_extend_neighbours hC u hu ⟨f,hf⟩ ?_ ?_
    · rintro ⟨i,v⟩
      cases v
      · obtain ⟨h1,h2,h3⟩ := mem_inColour.mp (ha i)
        exact ⟨h1,h2,h3.symm ▸ hc₀z⟩
      · obtain ⟨h1,h2,h3,_⟩ := mem_offColour.mp (hb i)
        exact ⟨h1,h2,h3⟩
    · intro i
      obtain ⟨_,ha1,haC⟩ := mem_inColour.mp (ha i)
      obtain ⟨_,hb1,hbC,hbn⟩ := mem_offColour.mp (hb i)
      exact pairing_colours (a i) (b i) ha1 hb1 (haC.symm ▸ hc₀z) hbC
        (fun h => hbn (h.symm.trans haC))
  · have hcolors : ∀ c : ZMod 2 × ZMod 2, c ≠ 0 →
        ∃ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ ≠ c ∧ c₂ ≠ c ∧ c₁ ≠ c₂ ∧
          ∀ d, d ≠ 0 → d ≠ c → d = c₁ ∨ d = c₂ := by decide
    obtain ⟨c₁,c₂,hc₁z,hc₂z,hc₁,hc₂,hc₁₂,hcover⟩ := hcolors c₀ hc₀z
    have hunion : offColour T c₀ = inColour T c₁ ∪ inColour T c₂ := by
      ext x
      rw [mem_offColour,Finset.mem_union,mem_inColour,mem_inColour]
      constructor
      · rintro ⟨hx,hx1,hxC,hxn⟩
        exact (hcover _ hxC hxn).imp (fun h => ⟨hx,hx1,h⟩) (fun h => ⟨hx,hx1,h⟩)
      · rintro (⟨hx,hx1,hxC⟩ | ⟨hx,hx1,hxC⟩)
        · exact ⟨hx,hx1,hxC.symm ▸ hc₁z,hxC.symm ▸ hc₁⟩
        · exact ⟨hx,hx1,hxC.symm ▸ hc₂z,hxC.symm ▸ hc₂⟩
    have hs₁ := hmax c₁ (Finset.mem_erase.mpr ⟨hc₁z,mem_univ _⟩)
    have hs₂ := hmax c₂ (Finset.mem_erase.mpr ⟨hc₂z,mem_univ _⟩)
    have htotal := Finset.card_union_le (inColour T c₁) (inColour T c₂)
    rw [← hunion] at htotal
    obtain ⟨a₁,a₂,ha₁,ha₂,ha⟩ := card_in_colour_of_lt_three (T := T) c₀ (by omega)
    obtain ⟨b₁,b₂,hb₁,hb₂,hb⟩ := card_in_colour_of_lt_three (T := T) c₁ (by omega)
    obtain ⟨d₁,d₂,hd₁,hd₂,hd⟩ := card_in_colour_of_lt_three (T := T) c₂ (by omega)
    have hdiff {x y : FibreLabel} {c d : ZMod 2 × ZMod 2}
        (hx : x ∈ inColour T c) (hy : y ∈ inColour T d) (hcd : c ≠ d) : x ≠ y := by
      rintro rfl
      exact hcd ((mem_inColour.mp hx).2.2.symm.trans (mem_inColour.mp hy).2.2)
    have hedge {x y : FibreLabel} {c d : ZMod 2 × ZMod 2}
        (hx : x ∈ inColour T c) (hy : y ∈ inColour T d) (hc : c ≠ 0) (hd : d ≠ 0)
        (hcd : c ≠ d) : activePairing x.1 y.1 ≠ 0 := by
      obtain ⟨_,hx1,hxC⟩ := mem_inColour.mp hx
      obtain ⟨_,hy1,hyC⟩ := mem_inColour.mp hy
      exact pairing_colours x y hx1 hy1 (hxC.symm ▸ hc) (hyC.symm ▸ hd)
        (fun h => hcd (hxC.symm.trans (h.trans hyC)))
    let g (z : Fin 3 × Bool) := if z.2 then ![b₁,d₁,d₂] z.1 else ![a₁,a₂,b₂] z.1
    have hinj : Function.Injective g := by
      have hA₁B₁ := hdiff ha₁ hb₁ hc₁.symm
      have hA₂B₁ := hdiff ha₂ hb₁ hc₁.symm
      have hA₁B₂ := hdiff ha₁ hb₂ hc₁.symm
      have hA₂B₂ := hdiff ha₂ hb₂ hc₁.symm
      have hA₁D₁ := hdiff ha₁ hd₁ hc₂.symm
      have hA₂D₁ := hdiff ha₂ hd₁ hc₂.symm
      have hA₁D₂ := hdiff ha₁ hd₂ hc₂.symm
      have hA₂D₂ := hdiff ha₂ hd₂ hc₂.symm
      have hB₁D₁ := hdiff hb₁ hd₁ hc₁₂
      have hB₂D₁ := hdiff hb₂ hd₁ hc₁₂
      have hB₁D₂ := hdiff hb₁ hd₂ hc₁₂
      have hB₂D₂ := hdiff hb₂ hd₂ hc₁₂
      let l : List FibreLabel := [a₁,b₁,a₂,d₁,b₂,d₂]
      have hn : l.Nodup := nodup_six_of_pairwise _ _ _ _ _ _
        hA₁B₁ ha hA₁D₁ hA₁B₂ hA₁D₂ hA₂B₁.symm hB₁D₁ hb hB₁D₂
        hA₂D₁ hA₂B₂ hA₂D₂ hB₂D₁.symm hd hB₂D₂
      let index (z : Fin 3 × Bool) : Fin l.length :=
        ⟨2 * z.1.val + z.2.toNat, by
          change 2 * z.1.val + z.2.toNat < 6
          cases z.2 <;> simp_all <;> omega⟩
      have hi : Function.Injective index := by
        intro x y h
        have hv : 2*x.1.val + x.2.toNat = 2*y.1.val + y.2.toNat := congrArg Fin.val h
        exact (show ∀ x y : Fin 3 × Bool,
          2*x.1.val + x.2.toNat = 2*y.1.val + y.2.toNat → x = y by decide) x y hv
      have he : g = l.get ∘ index := by
        funext z
        obtain ⟨i,v⟩ := z
        fin_cases i <;> cases v <;> rfl
      rw [he]
      exact (List.nodup_iff_injective_get.mp hn).comp hi
    have hel {x : FibreLabel} {c : ZMod 2 × ZMod 2} (hx : x ∈ inColour T c) (hc : c ≠ 0) :
        x ∈ T ∧ x.1 1 = 0 ∧ activeColour x ≠ 0 := by
      obtain ⟨ha,hb,he⟩ := mem_inColour.mp hx
      exact ⟨ha,hb,he.symm ▸ hc⟩
    refine fibre_pairs_extend_neighbours hC u hu ⟨g,hinj⟩ ?_ ?_
    · rintro ⟨i,v⟩
      fin_cases i <;> cases v
      exacts [hel ha₁ hc₀z,hel hb₁ hc₁z,hel ha₂ hc₀z,hel hd₁ hc₂z,hel hb₂ hc₁z,hel hd₂ hc₂z]
    · intro i
      fin_cases i
      exacts [hedge ha₁ hb₁ hc₀z hc₁z hc₁.symm,
        hedge ha₂ hd₁ hc₀z hc₂z hc₂.symm,hedge hb₂ hd₂ hc₁z hc₂z hc₁₂]

end PauliTomography

#print axioms PauliTomography.nearFirst_card_le_three
#print axioms PauliTomography.exists_colour_with_at_most_three_other_labels
