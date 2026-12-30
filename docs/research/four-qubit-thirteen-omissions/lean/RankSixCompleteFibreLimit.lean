import RankSixRetainedCentre
import RankSixPhysicalAlignment

open Matrix Finset

namespace PauliTomography

private def activeCentralEmb : (PauliLabel 3 × Fin 2) ↪ PauliLabel 4 :=
  ⟨fun x => threeActiveCentralLabel x.1 x.2,threeActiveCentralLabel_injective⟩

private noncomputable def completeImage (S : Set (PauliLabel 4)) : Finset (PauliLabel 4) :=
  ((threeActiveComplete S) ×ˢ (univ : Finset (Fin 2))).map activeCentralEmb

private theorem completeImage_subset (S : Set (PauliLabel 4)) : completeImage S ⊆ omittedLabels S := by
  intro x hx
  obtain ⟨⟨p,z⟩,hP,rfl⟩ := Finset.mem_map.mp hx
  exact mem_omittedLabels.mpr ((threeActiveComplete_mem.mp (Finset.mem_product.mp hP).1).2 z)

private theorem completeImage_size (S : Set (PauliLabel 4)) :
    (completeImage S).card = 2 * (threeActiveComplete S).card := by
  simp [completeImage,mul_comm]

private theorem pairing_zero_completeImage (S : Set (PauliLabel 4))
    (hpair : ∀ p ∈ threeActiveComplete S, ∀ q ∈ threeActiveComplete S, commutationPairing p q = 0)
    (x y : PauliLabel 4) (hx : x ∈ completeImage S) (hy : y ∈ completeImage S) :
    commutationPairing x y = 0 := by
  obtain ⟨⟨p,z⟩,hP,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨⟨q,w⟩,hQ,rfl⟩ := Finset.mem_map.mp hy
  change commutationPairing (threeActiveCentralLabel p z) (threeActiveCentralLabel q w) = 0
  rw [threeActiveCentralLabel_pairing]
  exact hpair p (Finset.mem_product.mp hP).1 q (Finset.mem_product.mp hQ).1

theorem exists_three_pairs_of_rank_six {n : ℕ} {S : Set (PauliLabel n)}
    (hrank : (omittedCommutationMatrix S).rank = 6) :
    ∃ f : Fin 3 × Bool ↪ PauliLabel n, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  classical
  let M := omittedCommutationMatrix S
  have hsymm : ∀ i j, M i j = M j i := fun i j => commutationPairing_symm i.val j.val
  obtain ⟨b,hb⟩ := exists_nonsingular_principal_of_rank M hsymm
  obtain ⟨k,u,hk,hu⟩ := exists_matching_of_alternating_det_ne_zero (M.submatrix b b)
    (fun i j => hsymm (b i) (b j)) (fun i => commutationPairing_diag (b i).val) hb
  change M.rank = 6 at hrank
  have h : 3 ≤ k := by omega
  let e := ((Fin.castLEEmb h).prodMap (Function.Embedding.refl Bool)).trans
    (u.trans (b.trans (Function.Embedding.subtype _)))
  refine ⟨e,fun z => mem_omittedLabels.mp (b (u (Fin.castLEEmb h z.1,z.2))).property, ?_⟩
  intro i
  rw [commutationPairing_symm]
  exact hu (Fin.castLEEmb h i)

theorem exists_anticommuting_complete_of_ge_five {S : Set (PauliLabel 4)}
    (hrank : (omittedCommutationMatrix S).rank = 6) (hcard : (omittedLabels S).card = 12)
    (hfive : 5 ≤ (threeActiveComplete S).card) :
    ∃ p ∈ threeActiveComplete S, ∃ q ∈ threeActiveComplete S, commutationPairing p q ≠ 0 := by
  classical
  by_contra! hn
  let W := omittedLabels S \ completeImage S
  have hW : W.card ≤ 2 := by
    unfold W
    rw [Finset.card_sdiff_of_subset (completeImage_subset S),hcard,completeImage_size]
    omega
  obtain ⟨f,hf,hp⟩ := exists_three_pairs_of_rank_six hrank
  have hchoice (i : Fin 3) : ∃ b : Bool, f (i,b) ∈ W := by
    by_contra! h
    apply hp i
    apply pairing_zero_completeImage S hn
    · by_contra he
      exact h false (Finset.mem_sdiff.mpr ⟨mem_omittedLabels.mpr (hf (i,false)),he⟩)
    · by_contra he
      exact h true (Finset.mem_sdiff.mpr ⟨mem_omittedLabels.mpr (hf (i,true)),he⟩)
  choose b hb using hchoice
  let g (i : Fin 3) : W := ⟨f (i,b i),hb i⟩
  have hgi : Function.Injective g := fun i j h => congrArg Prod.fst (f.injective (congrArg Subtype.val h))
  have hh := Fintype.card_le_of_injective g hgi
  rw [Fintype.card_fin,Fintype.card_coe] at hh
  omega

private theorem complete_active_four_pairs {S : Set (PauliLabel 4)}
    (f : Fin 3 × Bool ↪ threeActiveComplete S)
    (hf : ∀ i, commutationPairing (f (i,false)).val (f (i,true)).val ≠ 0) :
    ∃ e : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, e u ∉ S) ∧
      ∀ i, commutationPairing (e (i,false)) (e (i,true)) ≠ 0 := by
  let g (u : Fin 4 × Bool) : PauliLabel 4 :=
    Fin.cases (threeActiveCentralLabel (f (0,u.2)).val 1)
      (fun i => threeActiveCentralLabel (f (i,u.2)).val 0) u.1
  have hg : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        have he : ((f (0,a)).val,(1 : Fin 2)) = ((f (0,b)).val,1) :=
          threeActiveCentralLabel_injective h
        have hab : a = b := congrArg Prod.snd (f.injective (Subtype.ext (congrArg Prod.fst he)))
        exact Prod.ext rfl hab
      · intro h
        have he : ((f (0,a)).val,(1 : Fin 2)) = ((f (j,b)).val,0) :=
          threeActiveCentralLabel_injective h
        have hb : (1 : Fin 2) = 0 := congrArg (fun x : PauliLabel 3 × Fin 2 => x.2) he
        contradiction
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        have he : ((f (i,a)).val,(0 : Fin 2)) = ((f (0,b)).val,1) :=
          threeActiveCentralLabel_injective h
        have hb : (0 : Fin 2) = 1 := congrArg (fun x : PauliLabel 3 × Fin 2 => x.2) he
        contradiction
      · intro h
        have he : ((f (i,a)).val,(0 : Fin 2)) = ((f (j,b)).val,0) :=
          threeActiveCentralLabel_injective h
        have huv : (i,a) = (j,b) := f.injective (Subtype.ext (congrArg Prod.fst he))
        exact congrArg (fun z : Fin 3 × Bool => (z.1.succ,z.2)) huv
  refine ⟨⟨g,hg⟩,?_,?_⟩
  · rintro ⟨i,a⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (threeActiveComplete_mem.mp (f (0,a)).property).2 1
    · exact (threeActiveComplete_mem.mp (f (j,a)).property).2 0
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change commutationPairing (threeActiveCentralLabel (f (0,false)).val 1)
        (threeActiveCentralLabel (f (0,true)).val 1) ≠ 0
      rw [threeActiveCentralLabel_pairing]
      exact hf 0
    · change commutationPairing (threeActiveCentralLabel (f (j,false)).val 0)
        (threeActiveCentralLabel (f (j,true)).val 0) ≠ 0
      rw [threeActiveCentralLabel_pairing]
      exact hf j

/-- Six complete fibres would already double a matching edge of a
nonsingular active commutation submatrix to obtain four pairs. -/
theorem three_active_complete_card_le_five {S : Set (PauliLabel 4)}
    (hrank : (omittedCommutationMatrix S).rank = 6) (hcard : (omittedLabels S).card = 12)
    (hNo : ¬ ∃ e : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, e u ∉ S) ∧
      ∀ i, commutationPairing (e (i,false)) (e (i,true)) ≠ 0) : (threeActiveComplete S).card ≤ 5 := by
  classical
  let C := threeActiveComplete S
  have hbound := Finset.card_le_card (completeImage_subset S)
  rw [completeImage_size,hcard] at hbound
  by_contra! h
  have hc : C.card = 6 := by
    change 5 < C.card at h
    change 2 * C.card ≤ 12 at hbound
    omega
  have hv : completeImage S = omittedLabels S := by
    apply Finset.eq_of_subset_of_card_le (completeImage_subset S)
    rw [completeImage_size,hcard,hc]
  have hchoice (p : omittedLabels S) : ∃ (q : C) (z : Fin 2), threeActiveCentralLabel q.val z = p.val := by
    have hp : p.val ∈ completeImage S := hv.symm ▸ p.property
    obtain ⟨⟨q,z⟩,hQ,hp⟩ := Finset.mem_map.mp hp
    exact ⟨⟨q,(Finset.mem_product.mp hQ).1⟩,z,hp⟩
  choose q z hq using hchoice
  let A : Matrix C C (ZMod 2) := Matrix.of fun p q => commutationPairing p.val q.val
  have hmat : A.submatrix q q = omittedCommutationMatrix S := by
    ext i j
    change commutationPairing (q i).val (q j).val = commutationPairing i.val j.val
    rw [← threeActiveCentralLabel_pairing _ _ (z i) (z j),hq,hq]
  have hlow := Matrix.rank_submatrix_le A q q
  rw [hmat,hrank] at hlow
  obtain ⟨p,hp⟩ := exists_nonsingular_principal_of_rank A (fun i j => commutationPairing_symm i.val j.val)
  obtain ⟨k,f,hk,hf⟩ := exists_matching_of_alternating_det_ne_zero (A.submatrix p p)
    (fun i j => commutationPairing_symm (p i).val (p j).val) (fun i => commutationPairing_diag (p i).val) hp
  have hk₃ : 3 ≤ k := by omega
  let g := ((Fin.castLEEmb hk₃).prodMap (Function.Embedding.refl Bool)).trans (f.trans p)
  apply hNo
  refine complete_active_four_pairs g (fun i => ?_)
  rw [commutationPairing_symm]
  exact hf (Fin.castLEEmb hk₃ i)

end PauliTomography

#print axioms PauliTomography.exists_anticommuting_complete_of_ge_five
#print axioms PauliTomography.three_active_complete_card_le_five
