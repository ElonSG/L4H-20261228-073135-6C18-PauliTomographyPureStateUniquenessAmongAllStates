import RankFourOneNeighbourTrace
import ThirteenOmissionRank

open Finset Matrix

namespace PauliTomography

private noncomputable def physicalOmittedChart (S : Set (PauliLabel 4)) : Finset FibreLabel := by
  classical
  exact univ.filter (fun q => q ∈ physicalOmittedFibres S)

private theorem physicalOmittedChart_mem (S : Set (PauliLabel 4)) (q : FibreLabel) :
    q ∈ physicalOmittedChart S ↔ physicalFibreLabel q ∉ S := by
  classical
  unfold physicalOmittedChart
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

private theorem physicalOmittedChart_card (S : Set (PauliLabel 4))
    (hform : ∀ q ∉ S, ∃ x, physicalFibreLabel x = q) : (physicalOmittedChart S).card = (omittedLabels S).card := by
  classical
  have he : (physicalOmittedChart S).image physicalFibreLabel = omittedLabels S := by
    ext q
    rw [Finset.mem_image,mem_omittedLabels]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (physicalOmittedChart_mem S x).mp hx
    · intro h
      obtain ⟨x,rfl⟩ := hform q h
      exact ⟨x,(physicalOmittedChart_mem S x).mpr h,rfl⟩
  rw [← he,Finset.card_image_of_injective _ physicalFibreLabel_injective]

private theorem first_active_pairing (x : ActiveFour) : activePairing (activeUnit 0) x = x 1 := by
  simp [activePairing,activeUnit]

private theorem central_axis_labels_card :
    ((univ : Finset CentralTwo).erase 0).card = 3 := by decide

private theorem trace_centre_exists_retained_of_one_neighbour {S : Set (PauliLabel 4)}
    (hcard : (physicalOmittedChart S).card = 13)
    (hC : fibre (physicalOmittedFibres S) (activeUnit 0) = univ)
    (hNear : (nearFirst (physicalOmittedFibres S)).card = 1)
    (h4 : FourFibrePairs (physicalOmittedFibres S)) :
    ∃ w : CentralTwo, w ≠ 0 ∧ physicalFibreLabel (0,w) ∈ S := by
  classical
  by_contra! h
  let T := physicalOmittedChart S
  let J := (univ : Finset CentralTwo).image (fun w => ((activeUnit 0,w) : FibreLabel))
  let Z := ((univ : Finset CentralTwo).erase 0).image (fun w => ((0,w) : FibreLabel))
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hNear
  have huT : u ∈ T ∧ u.1 1 ≠ 0 := by
    have hu' : u ∈ nearFirst (physicalOmittedFibres S) := hu.symm ▸ mem_singleton_self _
    exact ⟨(physicalOmittedChart_mem S u).mpr (mem_nearFirst.mp hu').1,(mem_nearFirst.mp hu').2⟩
  have hNearEq (q : FibreLabel) (hq : q ∈ T) (hq' : q.1 1 ≠ 0) : q = u := by
    have hq'' : q ∈ nearFirst (physicalOmittedFibres S) :=
      mem_nearFirst.mpr ⟨(physicalOmittedChart_mem S q).mp hq,hq'⟩
    rw [hu] at hq''
    exact Finset.mem_singleton.mp hq''
  have hj (x : ActiveFour) : Function.Injective (fun w : CentralTwo => (x,w)) := by
    intro p q h
    exact congrArg (fun w : FibreLabel => w.2) h
  have hJ : J.card = 4 := by
    unfold J
    rw [Finset.card_image_of_injective _ (hj _),Finset.card_univ]
    decide
  have hZ : Z.card = 3 := by
    unfold Z
    rw [Finset.card_image_of_injective _ (hj _),central_axis_labels_card]
  have hJm (q : FibreLabel) (hq : q ∈ J) : q.1 = activeUnit 0 := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
    rfl
  have hZm (q : FibreLabel) (hq : q ∈ Z) : q.1 = 0 := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
    rfl
  have hd : Disjoint J Z := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact (by decide : activeUnit 0 ≠ 0) ((hJm q hq).symm.trans (hZm q hq'))
  have hD : u ∉ J ∪ Z := by
    intro h
    apply huT.2
    rcases Finset.mem_union.mp h with h | h
    · rw [hJm u h]
      decide
    · rw [hZm u h]
      rfl
  let E := insert u (J ∪ Z)
  have hE : E.card = 8 := by rw [Finset.card_insert_of_notMem hD,Finset.card_union_of_disjoint hd,hJ,hZ]
  have hEsub : E ⊆ T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact huT.1
    · rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hq
        exact (physicalOmittedChart_mem S _).mpr (complete_first_labels hC w)
      · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
        exact (physicalOmittedChart_mem S _).mpr (h w (Finset.mem_erase.mp hw).1)
  let R := T \ E
  have hR : R.card = 5 := by
    unfold R
    rw [Finset.card_sdiff_of_subset hEsub,hcard,hE]
  obtain ⟨f,hf,hpair⟩ := h4
  have hfT (v : Fin 4 × Bool) : f v ∈ T := (physicalOmittedChart_mem S (f v)).mpr (hf v)
  have hF (v : Fin 4 × Bool) : f v ∉ R → f v = u ∨ f (v.1,!v.2) = u := by
    intro hn
    have he : f v ∈ E := by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hfT v,h⟩)
    rcases Finset.mem_insert.mp he with hh | hh
    · exact Or.inl hh
    · have hAnti : activePairing (f v).1 (f (v.1,!v.2)).1 ≠ 0 := by
        obtain ⟨i,b⟩ := v
        cases b
        · exact hpair i
        · rw [activePairing_symmetric]
          exact hpair i
      rcases Finset.mem_union.mp hh with hJ' | hZ'
      · right
        have hN : (f (v.1,!v.2)).1 1 ≠ 0 := by rwa [hJm _ hJ',first_active_pairing] at hAnti
        exact hNearEq _ (hfT _) hN
      · rw [hZm _ hZ'] at hAnti
        exact (hAnti (by simp [activePairing])).elim
  let F := (univ : Finset (Fin 4 × Bool)).map f
  have hF8 : F.card = 8 := by simp [F]
  obtain ⟨w,hw⟩ : ∃ v : Fin 4 × Bool, f v = u := by
    by_contra! h
    have hsub : F ⊆ R := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
      by_contra hh
      exact (hF v hh).elim (h v) (h (v.1,!v.2))
    have hle := Finset.card_le_card hsub
    omega
  have hsub : F ⊆ R ∪ {f (w.1,false),f (w.1,true)} := by
    intro q hq
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hq
    by_cases hr : f v ∈ R
    · exact Finset.mem_union_left _ hr
    · have hi : v.1 = w.1 := by
        rcases hF v hr with hv | hv
        · exact congrArg (fun v : Fin 4 × Bool => v.1) (f.injective (hv.trans hw.symm))
        · have he : (v.1,!v.2) = w := f.injective (hv.trans hw.symm)
          have he' := congrArg (fun z : Fin 4 × Bool => z.1) he
          exact he'
      apply Finset.mem_union_right
      obtain ⟨i,b⟩ := v
      change i = w.1 at hi
      rw [hi]
      cases b <;> simp
  have hl := Finset.card_le_card hsub
  have hU := Finset.card_union_le R ({f (w.1,false),f (w.1,true)} : Finset FibreLabel)
  have hp := Finset.card_insert_le (f (w.1,false)) ({f (w.1,true)} : Finset FibreLabel)
  rw [Finset.card_singleton] at hp
  omega

/-- In the four-qubit rank-four chart, a first complete fibre with one
neighbour cannot occur in a thirteen-omission UDP/UDA separation. -/
theorem pauliUDA_of_thirteen_first_full_one_neighbour {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcount : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ x, physicalFibreLabel x = q)
    (hC : fibre (physicalOmittedFibres S) (activeUnit 0) = univ)
    (hNear : (nearFirst (physicalOmittedFibres S)).card = 1)
    (h4 : FourFibrePairs (physicalOmittedFibres S)) : pauliUDA S := by
  classical
  obtain ⟨r,hr0,hr⟩ := trace_centre_exists_retained_of_one_neighbour
    ((physicalOmittedChart_card S hform).trans hcount) hC hNear h4
  have hE : ∀ r : CentralTwo, r ≠ 0 →
      ∃ z z' : CentralTwo, ∀ t, t ≠ 0 → t ≠ z → t ≠ z' → t = r := by decide
  obtain ⟨z,z',hz⟩ := hE r hr0
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hNear
  have hin : u ∈ nearFirst (physicalOmittedFibres S) := hu.symm ▸ mem_singleton_self _
  obtain ⟨hm,hu1⟩ := mem_nearFirst.mp hin
  apply pauliUDA_of_thirteen_with_two_central_frequencies_and_singleton hUDP hcount hform z z'
    (fun t ht hn hn' => (hz t ht hn hn').symm ▸ hr) (activePauliLabel u.1) u.2 hm
  intro w hw
  by_contra hw'
  have hN : (u.1,w) ∈ nearFirst (physicalOmittedFibres S) := mem_nearFirst.mpr ⟨hw',hu1⟩
  rw [hu] at hN
  exact hw (congrArg Prod.snd (Finset.mem_singleton.mp hN))

end PauliTomography

#print axioms PauliTomography.pauliUDA_of_thirteen_first_full_one_neighbour
