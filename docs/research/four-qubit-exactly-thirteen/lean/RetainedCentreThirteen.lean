import FiveCompleteCommuting
import RankSixFibreChart
import RankSixCompleteFibreLimit
import OmittedRankTransport
import IdlePauliKernel

open Matrix Finset Unitary

namespace PauliTomography

private theorem complete_direction_label_budget {S : Set (PauliLabel 4)}
    (hcard : (omittedLabels S).card ≤ 13) : (threeActiveComplete S).card ≤ 6 := by
  classical
  let C := threeActiveComplete S
  let f (x : C × Fin 2) : omittedLabels S :=
    ⟨threeActiveCentralLabel x.1.val x.2,mem_omittedLabels.mpr
      ((threeActiveComplete_mem.mp x.1.property).2 x.2)⟩
  have hf : Function.Injective f := by
    intro x y he
    have h := threeActiveCentralLabel_injective (a₁ := (x.1.val,x.2)) (a₂ := (y.1.val,y.2))
      (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun w : PauliLabel 3 × Fin 2 => w.2) h)
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hle
  change C.card ≤ 6
  omega

private theorem two_complete_pairs_of_six {S : Set (PauliLabel 4)}
    (hcard : (omittedLabels S).card ≤ 13) (hC : (threeActiveComplete S).card = 6)
    (hrank : (omittedCommutationMatrix S).rank = 6)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q) :
    ∃ f : Fin 2 × Bool ↪ PauliLabel 3, (∀ x, f x ∈ threeActiveComplete S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  classical
  obtain ⟨B,d,e,hB,hpair⟩ := exists_active_basis_for_rank_six hrank hform
  let C := threeActiveComplete S
  let q (x : Fin 3 × Bool) := (frozenBinaryEquiv 3).symm (B (e x))
  have hq : Function.Injective q := (frozenBinaryEquiv 3).symm.injective.comp
    (B.injective.comp e.injective)
  let Good := (univ : Finset (Fin 3)).filter (fun i => ∀ z, q (i,z) ∈ C)
  let Bad := {i : Fin 3 // ∃ z : Bool, q (i,z) ∉ C}
  have hn (i : Bad) : ∃ z : Bool, q (i.val,z) ∉ C := i.property
  choose z hz using hn
  let F : (C × Fin 2) ⊕ Bad → omittedLabels S := Sum.elim
    (fun x => ⟨threeActiveCentralLabel x.1.val x.2,mem_omittedLabels.mpr
        ((threeActiveComplete_mem.mp x.1.property).2 x.2)⟩)
    (fun i => ⟨threeActiveCentralLabel (q (i.val,z i)) (d (e (i.val,z i))),
        mem_omittedLabels.mpr (hB (e (i.val,z i)))⟩)
  have hF : Function.Injective F := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · have hh := threeActiveCentralLabel_injective (a₁ := (a.1.val,a.2)) (a₂ := (b.1.val,b.2))
        (congrArg Subtype.val h)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hh))
        (congrArg (fun w : PauliLabel 3 × Fin 2 => w.2) hh))
    · have hh := threeActiveCentralLabel_injective (a₁ := (a.1.val,a.2))
        (a₂ := (q (b.val,z b),d (e (b.val,z b)))) (congrArg Subtype.val h)
      have he : a.1.val = q (b.val,z b) := congrArg Prod.fst hh
      exact (hz b (he ▸ a.1.property)).elim
    · have hh := threeActiveCentralLabel_injective (a₁ := (q (a.val,z a),d (e (a.val,z a))))
        (a₂ := (b.1.val,b.2)) (congrArg Subtype.val h)
      have he : q (a.val,z a) = b.1.val := congrArg Prod.fst hh
      exact (hz a (he.symm ▸ b.1.property)).elim
    · have hh := threeActiveCentralLabel_injective (a₁ := (q (a.val,z a),d (e (a.val,z a))))
        (a₂ := (q (b.val,z b),d (e (b.val,z b)))) (congrArg Subtype.val h)
      exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst (hq (congrArg Prod.fst hh))))
  have hBudget := Fintype.card_le_of_injective F hF
  change C.card = 6 at hC
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hC] at hBudget
  let goodEquiv : Good ≃ {i : Fin 3 // ∀ z, q (i,z) ∈ C} :=
    Equiv.subtypeEquivRight (fun i => by simp [Good])
  let badEquiv : Bad ≃ {i : Fin 3 // ¬ ∀ z, q (i,z) ∈ C} :=
    Equiv.subtypeEquivRight (fun i => not_forall.symm)
  have hsplit : Good.card + Fintype.card Bad = 3 := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun i : Fin 3 => ∀ z, q (i,z) ∈ C))
    rw [Fintype.card_sum,← Fintype.card_congr goodEquiv,← Fintype.card_congr badEquiv,
      Fintype.card_coe,Fintype.card_fin] at h
    exact h
  have hg : 2 ≤ Good.card := by omega
  let chooseGood : Fin 2 ↪ Good := (Fin.castLEEmb hg).trans
    (Fintype.equivFinOfCardEq (Fintype.card_coe Good)).symm.toEmbedding
  let f : Fin 2 × Bool ↪ PauliLabel 3 :=
    ⟨fun x => q ((chooseGood x.1).val,x.2),by
      intro x y h
      have h := hq h
      exact Prod.ext (chooseGood.injective (Subtype.ext (congrArg Prod.fst h)))
        (congrArg (fun w : Fin 3 × Bool => w.2) h)⟩
  refine ⟨f,fun x => (goodEquiv (chooseGood x.1)).property x.2,?_⟩
  intro i
  rw [commutationPairing_eq_binary]
  change frozenBinaryPairing
    (frozenBinaryEquiv 3 (q ((chooseGood i).val,false)))
    (frozenBinaryEquiv 3 (q ((chooseGood i).val,true))) ≠ 0
  simpa only [q,Equiv.apply_symm_apply] using hpair (chooseGood i).val

private theorem one_complete_pair {S : Set (PauliLabel 4)}
    (h : ¬ ∀ p ∈ threeActiveComplete S, ∀ q ∈ threeActiveComplete S, commutationPairing p q = 0) :
    ∃ f : Fin 1 × Bool ↪ PauliLabel 3, (∀ x, f x ∈ threeActiveComplete S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  push Not at h
  obtain ⟨p,hp,q,hq,hpq⟩ := h
  have hne : p ≠ q := fun h => hpq (h ▸ commutationPairing_diag p)
  let f : Fin 1 × Bool ↪ PauliLabel 3 := ⟨fun z => if z.2 then q else p,by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hij : i = j := Subsingleton.elim _ _
    subst j
    cases b <;> cases c
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl⟩
  exact ⟨f,(by rintro ⟨i,b⟩; cases b; exacts [hp,hq]),fun _ => hpq⟩

/-- No rank-six separation with at most thirteen omissions can have the
aligned central Z measured. -/
theorem no_four_qubit_rank_six_separation_retained_centre_thirteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 6)
    (hcard : (omittedLabels S).card ≤ 13)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcentre : threeActiveCentralLabel 0 1 ∈ S) : pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,hR⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨A,hA,htrace,hp,hrA,a,ha⟩ := three_active_retained_centre_one_block hH hpos hform hcentre
  let C := threeActiveComplete S
  have hR' : 2 < A.rank := hrA.symm ▸ hR
  have hbound := complete_direction_label_budget hcard
  by_cases hsmall : C.card ≤ 4
  · exact (not_le_of_gt hR') ((three_active_four_term_one_positive C a hA ha htrace hp hsmall).2.1.le)
  have hlarge : 5 ≤ C.card := by omega
  have matched_exclusion (k : ℕ) (f : Fin k × Bool ↪ PauliLabel 3)
      (hf : ∀ x, f x ∈ C)
      (hPair : ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0)
      (hle : C.card ≤ 4 + k) : False := by
    have h := matched_support_gt_half_dimension C a hA ha htrace hp hR' k f hf
      (fun i => observables_anticommute_of_nonzero_pairing _ _ (hPair i))
    have ht : (C.card : ℝ) ≤ 4 + k := by exact_mod_cast hle
    norm_num at h
    linarith
  by_cases hfive : C.card = 5
  · by_cases hcomm : ∀ p ∈ C, ∀ q ∈ C, commutationPairing p q = 0
    · exact not_udp_of_five_commuting_complete hlarge hcomm hUDP
    · obtain ⟨f,hf,hp⟩ := one_complete_pair hcomm
      exact matched_exclusion 1 f hf hp (by omega)
  · have hsix : C.card = 6 := by unfold C at *; omega
    obtain ⟨f,hf,hp⟩ := two_complete_pairs_of_six hcard hsix hrank hform
    exact matched_exclusion 2 f hf hp (by omega)

/-- At thirteen omissions, any rank-six separation can be aligned to a
single central Z axis and must omit that central observable. -/
theorem four_qubit_thirteen_rank_six_separation_omits_centre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hrank : (omittedCommutationMatrix S).rank = 6) (hcard : (omittedLabels S).card ≤ 13) :
    ∃ (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
      (s : PauliLabel 4 → ℂ), (∀ q, s q ≠ 0) ∧
      (∀ q, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable q) = s q • pauliObservable (e q)) ∧
      (∀ q ∉ e '' S, ∃ p b, threeActiveCentralLabel p b = q) ∧
      (∀ p q, commutationPairing (e p) (e q) = commutationPairing p q) ∧
      threeActiveCentralLabel 0 1 ∉ e '' S := by
  have hspan : Module.finrank (ZMod 2) (omittedBinarySpan S) = 7 := by
    rcases rank_six_span_six_or_seven S hrank with h | h
    · exact (hbad (no_four_qubit_separation_of_rank_six_span_six hUDP hrank h)).elim
    · exact h
  obtain ⟨U,e,s,hs,hu,hform,hpair⟩ := exists_three_active_clifford_of_span_seven hspan
  refine ⟨U,e,s,hs,hu,hform,hpair,?_⟩
  intro hcentre
  have hrank' := (omitted_rank_image_eq e S hpair).trans hrank
  have hcard' := (omitted_card_image_eq e S).le.trans hcard
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hu S).mpr hUDP
  have hUDA' := no_four_qubit_rank_six_separation_retained_centre_thirteen hUDP' hrank' hcard' hform hcentre
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let K := conjStarAlgAut ℂ (RegisterMatrix 4) U H
  have hK : InMeasurementKernel (e '' S) K := (inMeasurementKernel_signed_unitary_iff U e s hs hu S H).mpr hH
  have hp := positiveCount_unitary_register U H hH.1 hK.1
  have hn : K ≠ 0 := by
    intro h
    have hz := hK.1.eigenvalues_eq_zero_iff.mpr h
    have hcount : positiveCount hK.1 = 0 := by
      unfold positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hz i.val,Pi.zero_apply,lt_self_iff_false] using i.property : False)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia (e '' S)).mp hUDA' _ hK hn).1
  omega

end PauliTomography

#print axioms PauliTomography.no_four_qubit_rank_six_separation_retained_centre_thirteen
#print axioms PauliTomography.four_qubit_thirteen_rank_six_separation_omits_centre
