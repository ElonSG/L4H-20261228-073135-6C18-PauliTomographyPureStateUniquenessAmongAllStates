import RankSixAggregateCertificate

open Finset

namespace PauliTomography

private theorem six_unit_injective_again : Function.Injective sixUnit := by decide

private theorem zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x

private theorem six_add_self (x : SixVector) : x + x = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

private theorem six_add_eq_zero_of_eq {x y : SixVector} (h : x = y) : x+y = 0 := h ▸ six_add_self x

private theorem six_add_eq_of_zero {x y : SixVector} (h : x+y = 0) : x = y := by
  calc
    x = x + (y+y) := by rw [six_add_self,add_zero]
    _ = y := by rw [← add_assoc,h,zero_add]

private theorem six_pair_sum_opposite (a b c d : SixVector) (h : a+b+c+d=0) : a+b = c+d := by
  apply six_add_eq_of_zero
  simpa only [add_assoc] using h

noncomputable def quartetPairSums (q : Fin 4 → SixVector) : Finset SixVector := by
  classical
  exact {q 0 + q 1, q 0 + q 2, q 0 + q 3}

theorem six_quartet_pair_sum_mem (q : Fin 4 → SixVector) (hq : (∑ j, q j) = 0)
    (i j : Fin 4) (hn : i ≠ j) : q i + q j ∈ quartetPairSums q := by
  classical
  rw [Fin.sum_univ_four] at hq
  have h01 := (six_pair_sum_opposite (q 0) (q 1) (q 2) (q 3) (by simpa only [add_assoc] using hq)).symm
  have h02 := (six_pair_sum_opposite (q 0) (q 2) (q 1) (q 3) (by simpa only [add_left_comm,add_assoc] using hq)).symm
  have h03 := (six_pair_sum_opposite (q 0) (q 3) (q 1) (q 2) (by simpa only [add_left_comm,add_comm,add_assoc] using hq)).symm
  have hp : ∀ i j : Fin 4, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨
      (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 1) := by decide
  rcases hp i j hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [quartetPairSums]
  · simp [quartetPairSums]
  · simp [quartetPairSums]
  · rw [add_comm]; simp [quartetPairSums]
  · rw [add_comm]; simp [quartetPairSums]
  · rw [add_comm]; simp [quartetPairSums]
  · rw [h01]; simp [quartetPairSums]
  · rw [h02]; simp [quartetPairSums]
  · rw [h03]; simp [quartetPairSums]
  · rw [add_comm,h01]; simp [quartetPairSums]
  · rw [add_comm,h02]; simp [quartetPairSums]
  · rw [add_comm,h03]; simp [quartetPairSums]

private theorem quartetPairSums_card_le (q : Fin 4 → SixVector) : (quartetPairSums q).card ≤ 3 := by
  classical
  unfold quartetPairSums
  calc
    _ ≤ ({q 0+q 2,q 0+q 3} : Finset SixVector).card + 1 := Finset.card_insert_le _ _
    _ ≤ 3 := by
      have h := Finset.card_insert_le (q 0+q 2) ({q 0+q 3} : Finset SixVector)
      simp only [Finset.card_singleton] at h
      omega

noncomputable def quartetColumns (q : Fin 4 → SixVector) : Finset (Fin 6) := by
  classical
  exact univ.filter (fun i => ∃ j, q j i = 1)

theorem mem_quartetColumns {q : Fin 4 → SixVector} {i : Fin 6} :
    i ∈ quartetColumns q ↔ ∃ j, q j i = 1 := by
  classical
  simp [quartetColumns]

private theorem zero_outside_quartetColumns (q : Fin 4 → SixVector) (j : Fin 4) {i : Fin 6}
    (hi : i ∉ quartetColumns q) : q j i = 0 :=
  (zmodTwo_eq_zero_or_one _).resolve_right (fun h => hi (mem_quartetColumns.mpr ⟨j,h⟩))

private theorem quartetColumns_card_ge (q : Fin 4 → SixVector) (huniq : Function.Injective q)
    (hzero : ∀ j, q j ≠ 0) : 3 ≤ (quartetColumns q).card := by
  classical
  let I := quartetColumns q
  let f (j : Option (Fin 4)) (i : I) := j.elim 0 (fun t => q t i.val)
  have hinj : Function.Injective f := by
    intro j k h
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k =>
        exfalso
        apply hzero k
        funext i
        by_cases hi : i ∈ I
        · exact (congrFun h ⟨i,hi⟩).symm
        · exact zero_outside_quartetColumns q k hi
    | some j =>
      cases k with
      | none =>
        exfalso
        apply hzero j
        funext i
        by_cases hi : i ∈ I
        · exact congrFun h ⟨i,hi⟩
        · exact zero_outside_quartetColumns q j hi
      | some k =>
        congr 1
        apply huniq
        funext i
        by_cases hi : i ∈ I
        · exact congrFun h ⟨i,hi⟩
        · rw [zero_outside_quartetColumns q j hi,zero_outside_quartetColumns q k hi]
  have h := Fintype.card_le_of_injective f hinj
  have hh : 5 ≤ 2 ^ I.card := by simpa [Fintype.card_fun] using h
  by_contra! hl
  have he : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by change I.card < 3 at hl; omega
  rcases he with h0 | h0 | h0 <;> rw [h0] at hh <;> norm_num at hh

/-- If translating every used coordinate unit by a fixed point gives a
pair difference of the quartet, that quartet uses exactly three coordinates. -/
theorem quartetColumns_card_eq_three (q : Fin 4 → SixVector) (huniq : Function.Injective q)
    (hzero : ∀ j, q j ≠ 0) (y : SixVector)
    (htrans : ∀ i ∈ quartetColumns q, y + sixUnit i ∈ quartetPairSums q) :
    (quartetColumns q).card = 3 := by
  have hle : (quartetColumns q).card ≤ 3 := by
    classical
    let f (i : quartetColumns q) : quartetPairSums q := ⟨y+sixUnit i.val,htrans i i.property⟩
    have hf : Function.Injective f := fun i j h =>
      Subtype.ext (six_unit_injective_again (add_left_cancel (congrArg Subtype.val h)))
    have h := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_coe] at h
    exact h.trans (quartetPairSums_card_le q)
  exact hle.antisymm (quartetColumns_card_ge q huniq hzero)

private theorem six_injection_restrict_support (I : Finset (Fin 6)) {x y : SixVector}
    (hx : ∀ i ∉ I, x i = 0) (hy : ∀ i ∉ I, y i = 0)
    (h : ∀ i ∈ I, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ I
  · exact h i hi
  · rw [hx i hi,hy i hi]

/-- The exceptional binary quartet consists of the three coordinate
units on its used coordinates and their total sum. -/
theorem six_quartet_shape_of_bad_flips (q : Fin 4 → SixVector) (hu : Function.Injective q)
    (hzero : ∀ j, q j ≠ 0) (hq : (∑ j, q j) = 0) (y : SixVector)
    (hones : ∀ i ∈ quartetColumns q, y i = 1)
    (htrans : ∀ i ∈ quartetColumns q, y + sixUnit i ∈ quartetPairSums q) :
    (∀ i ∈ quartetColumns q, ∃ j, q j = sixUnit i) ∧ ∃ j, q j = y := by
  classical
  let I := quartetColumns q
  have hI : I.card = 3 := quartetColumns_card_eq_three q hu hzero y htrans
  let f (i : Fin 6) := y + sixUnit i
  have hf : Function.Injective f := fun i j h => six_unit_injective_again (add_left_cancel h)
  have hP : I.image f = quartetPairSums q := by
    apply Finset.eq_of_subset_of_card_le
    · rintro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact htrans i hi
    · rw [Finset.card_image_of_injective _ hf,hI]
      exact quartetPairSums_card_le q
  have hysupp (i : Fin 6) (hi : i ∉ I) : y i = 0 := by
    obtain ⟨k,hk⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
    have hki : i ≠ k := fun h => hi (h.symm ▸ hk)
    have he (v : SixVector) (hv : v ∈ quartetPairSums q) : v i = 0 := by
      simp only [quartetPairSums, Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp only [Pi.add_apply] <;>
        rw [zero_outside_quartetColumns q 0 hi,zero_outside_quartetColumns q _ hi,zero_add]
    have hz := he _ (htrans k hk)
    change y i + sixUnit k i = 0 at hz
    rwa [show sixUnit k i = 0 by simp [sixUnit,hki],add_zero] at hz
  let e : Fin 3 ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hI])
  let R (x : SixVector) (i : Fin 3) := x (e i).val
  have hre {x z : SixVector} (hx : ∀ i ∉ I, x i = 0) (hz : ∀ i ∉ I, z i = 0) (h : R x = R z) : x = z := by
    apply six_injection_restrict_support I hx hz
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have he := congrFun h j
    change x (e j).val = z (e j).val at he
    rwa [hj] at he
  have hRq : Function.Injective (fun j => R (q j)) := fun j k h => hu
    (hre (fun i hi => zero_outside_quartetColumns q j hi) (fun i hi => zero_outside_quartetColumns q k hi) h)
  have hRq0 (j : Fin 4) : R (q j) ≠ 0 := fun h => hzero j
    (hre (fun i hi => zero_outside_quartetColumns q j hi) (fun _ _ => rfl) h)
  let parity (x : Fin 3 → ZMod 2) := ∑ j, x j
  have hparity (j k : Fin 4) : parity (R (q j)) = parity (R (q k)) := by
    by_cases hjk : j = k
    · rw [hjk]
    have hm := six_quartet_pair_sum_mem q hq j k hjk
    rw [← hP] at hm
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    obtain ⟨l,hl⟩ := e.surjective ⟨i,hi⟩
    have hlocal (m : Fin 3) : q j (e m).val + q k (e m).val =
        (1 : ZMod 2) + (if m = l then 1 else 0) := by
      have hf' := congrFun he (e m).val
      change y (e m).val + sixUnit i (e m).val = _ at hf'
      rw [hones _ (e m).property] at hf'
      have hu' : sixUnit i (e m).val = if m = l then 1 else 0 := by
        by_cases hml : m = l
        · subst m
          simp [sixUnit,hl]
        · have hn : (e m).val ≠ i := fun hz => hml (e.injective ((Subtype.ext hz).trans hl.symm))
          simp [sixUnit,hml,hn]
      rw [hu'] at hf'
      exact hf'.symm
    have ht : parity (R (q j)) + parity (R (q k)) = 0 := by
      unfold parity
      rw [← Finset.sum_add_distrib]
      trans ∑ m : Fin 3, ((1 : ZMod 2) + if m = l then 1 else 0)
      · apply Finset.sum_congr rfl
        intro m _
        exact hlocal m
      · exact (show ∀ l : Fin 3, (∑ m : Fin 3, ((1 : ZMod 2) + if m = l then 1 else 0)) = 0 by decide) l
    exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ ht
  have hOdd (j : Fin 4) : parity (R (q j)) = 1 := by
    rcases zmodTwo_eq_zero_or_one (parity (R (q j))) with hz | hz
    · exfalso
      let f (k : Fin 4) : {x : Fin 3 → ZMod 2 // x ≠ 0 ∧ (∑ i, x i) = 0} :=
        ⟨R (q k),hRq0 k,(hparity k j).trans hz⟩
      have hf : Function.Injective f := fun u v h => hRq (congrArg Subtype.val h)
      have hc := Fintype.card_le_of_injective f hf
      rw [Fintype.card_fin,show Fintype.card {x : Fin 3 → ZMod 2 // x ≠ 0 ∧ (∑ i, x i) = 0} = 3 by decide] at hc
      omega
    · exact hz
  let f' (k : Fin 4) : {x : Fin 3 → ZMod 2 // (∑ i, x i) = 1} := ⟨R (q k),hOdd k⟩
  have hi' : Function.Injective f' := fun u v h => hRq (congrArg Subtype.val h)
  have hf' : Function.Surjective f' := by
    apply ((Fintype.bijective_iff_injective_and_card f').mpr ⟨hi',?_⟩).2
    rw [Fintype.card_fin]
    decide
  constructor
  · intro i hi
    obtain ⟨l,hl⟩ := e.surjective ⟨i,hi⟩
    have hE (m : Fin 3) : R (sixUnit i) m = if m = l then 1 else 0 := by
      by_cases hml : m = l
      · subst m
        simp [R,sixUnit,hl]
      · have hn : (e m).val ≠ i := fun hz => hml (e.injective ((Subtype.ext hz).trans hl.symm))
        simp [R,sixUnit,hml,hn]
    have hodd : parity (R (sixUnit i)) = 1 := by
      unfold parity
      simp_rw [hE]
      simp
    obtain ⟨j,hj⟩ := hf' ⟨R (sixUnit i),hodd⟩
    refine ⟨j,hre (fun k hk => zero_outside_quartetColumns q j hk) ?_ (congrArg Subtype.val hj)⟩
    intro k hk
    simp [sixUnit,show k ≠ i from fun h => hk (h.symm ▸ hi)]
  · have hodd : parity (R y) = 1 := by
      have h : R y = fun _ => 1 := funext fun j => hones _ (e j).property
      unfold parity
      rw [h]
      decide
    obtain ⟨j,hj⟩ := hf' ⟨R y,hodd⟩
    exact ⟨j,hre (fun k hk => zero_outside_quartetColumns q j hk) hysupp (congrArg Subtype.val hj)⟩

end PauliTomography

#print axioms PauliTomography.quartetColumns_card_eq_three

#print axioms PauliTomography.six_quartet_shape_of_bad_flips
