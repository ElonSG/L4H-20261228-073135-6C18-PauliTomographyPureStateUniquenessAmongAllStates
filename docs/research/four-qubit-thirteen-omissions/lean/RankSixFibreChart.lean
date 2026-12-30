import ThreeActiveFrequencyAggregate
import ThreeActiveQuartetKernel
import RankSixAggregateCertificate

open Matrix Finset

namespace PauliTomography

def rankSixBit (z : ZMod 2) : Fin 2 := if z = 0 then 0 else 1

def rankSixCentralEquiv : Fin 2 ≃ ZMod 2 where
  toFun z := if z = 0 then 0 else 1
  invFun := rankSixBit
  left_inv := by decide
  right_inv := by decide

theorem exists_active_basis_for_rank_six {S : Set (PauliLabel 4)}
    (hrank : (omittedCommutationMatrix S).rank = 6)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q) :
    ∃ (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (d : Fin 6 → Fin 2)
      (e : Fin 3 × Bool ≃ Fin 6),
      (∀ i, threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (B i)) (d i) ∉ S) ∧
      ∀ i, frozenBinaryPairing (B (e (i,false))) (B (e (i,true))) ≠ 0 := by
  classical
  let M := omittedCommutationMatrix S
  have hm : M.rank = 6 := hrank
  have hsymm : ∀ i j, M i j = M j i := fun i j => commutationPairing_symm i.val j.val
  obtain ⟨f,hf⟩ := exists_nonsingular_principal_of_rank M hsymm
  let ec : Fin 6 ≃ Fin M.rank := finCongr hm.symm
  let g : Fin 6 ↪ omittedLabels S := ec.toEmbedding.trans f
  have hg : (M.submatrix g g).det ≠ 0 := by
    change ((M.submatrix f f).submatrix ec ec).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact hf
  choose p d hpd using fun i => hform (g i).val (mem_omittedLabels.mp (g i).property)
  let v (i : Fin 6) := frozenBinaryEquiv 3 (p i)
  have hmat (i j : Fin 6) : (M.submatrix g g) i j = frozenBinaryPairing (v i) (v j) := by
    change commutationPairing (g i).val (g j).val = _
    rw [← hpd i,← hpd j,threeActiveCentralLabel_pairing,commutationPairing_eq_binary]
  have hlin : LinearIndependent (ZMod 2) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have haz : (M.submatrix g g) *ᵥ a = 0 := by
      funext j
      change (∑ k, (M.submatrix g g) j k * a k) = 0
      trans binaryPairingLinear (v j) (∑ k, a k • v k)
      · rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        change (M.submatrix g g) j k * a k = frozenBinaryPairing (v j) (a k • v k)
        rw [hmat,frozenBinaryPairing_smul_right,mul_comm]
      · rw [ha,map_zero]
    have hA : a = 0 := by
      by_contra hn
      exact hg (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a,hn,haz⟩)
    exact congrFun hA i
  have hbcard : Fintype.card (Fin 6) = Module.finrank (ZMod 2) (BinaryPauli 3) := by
    rw [Fintype.card_fin,binary_finrank]
  let B := basisOfLinearIndependentOfCardEqFinrank hlin hbcard
  have hB (i : Fin 6) : B i = v i := by simp [B]
  obtain ⟨k,e,hk,he⟩ := exists_matching_of_alternating_det_ne_zero (M.submatrix g g)
    (fun i j => hsymm (g i) (g j)) (fun i => commutationPairing_diag (g i).val) hg
  have hk3 : k = 3 := by omega
  subst k
  let e' : Fin 3 × Bool ≃ Fin 6 := Equiv.ofBijective e.toFun ⟨e.injective,
    (((Fintype.bijective_iff_injective_and_card e.toFun).mpr ⟨e.injective,by decide⟩).2)⟩
  refine ⟨B,d,e',fun i => ?_,fun i => ?_⟩
  · rw [hB,show (frozenBinaryEquiv 3).symm (v i) = p i from (frozenBinaryEquiv 3).symm_apply_apply _ ,hpd]
    exact mem_omittedLabels.mp (g i).property
  · rw [hB,hB,← hmat]
    change M (g (e (i,false))) (g (e (i,true))) ≠ 0
    rw [hsymm]
    exact he i

noncomputable def rankSixPhysicalEquiv (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) :
    SixFibreLabel ≃ PauliLabel 3 × Fin 2 :=
  Equiv.prodCongr ((B.equivFun.symm.toEquiv).trans (frozenBinaryEquiv 3).symm) rankSixCentralEquiv.symm

noncomputable def rankSixChartLabel (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (x : SixFibreLabel) : PauliLabel 4 :=
  threeActiveCentralLabel (rankSixPhysicalEquiv B x).1 (rankSixPhysicalEquiv B x).2

theorem rankSixChartLabel_spec (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (x : SixFibreLabel) :
    rankSixChartLabel B x = threeActiveCentralLabel
      ((frozenBinaryEquiv 3).symm (B.equivFun.symm x.1)) (rankSixBit x.2) := rfl

theorem rankSixChartLabel_injective (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) :
    Function.Injective (rankSixChartLabel B) := by
  intro x y h
  apply (rankSixPhysicalEquiv B).injective
  apply threeActiveCentralLabel_injective
  exact h

noncomputable def rankSixChartPairing (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3))
    (x y : SixVector) : ZMod 2 := frozenBinaryPairing (B.equivFun.symm x) (B.equivFun.symm y)

theorem rankSixChartLabel_pairing (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (x y : SixFibreLabel) :
    commutationPairing (rankSixChartLabel B x) (rankSixChartLabel B y) =
      rankSixChartPairing B x.1 y.1 := by
  rw [rankSixChartLabel_spec,rankSixChartLabel_spec,threeActiveCentralLabel_pairing,commutationPairing_eq_binary]
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

noncomputable def rankSixChart (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (S : Set (PauliLabel 4)) :
    Finset SixFibreLabel := by
  classical
  exact Finset.univ.filter (fun x => rankSixChartLabel B x ∉ S)

theorem rankSixChart_mem (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (S : Set (PauliLabel 4))
    (x : SixFibreLabel) : x ∈ rankSixChart B S ↔ rankSixChartLabel B x ∉ S := by
  classical
  simp [rankSixChart]

private theorem omission_chart_card {α : Type*} (T : Finset α) (S : Set (PauliLabel 4))
    (f : α → PauliLabel 4) (hf : Function.Injective f) (hm : ∀ x, x ∈ T ↔ f x ∉ S)
    (ha : ∀ q ∉ S, ∃ x, f x = q) : T.card = (omittedLabels S).card := by
  classical
  have he : T.image f = omittedLabels S := by
    ext q
    rw [Finset.mem_image,mem_omittedLabels]
    constructor
    · rintro ⟨p,hp,hq⟩
      exact hq ▸ (hm p).mp hp
    · intro hq
      obtain ⟨x,hx⟩ := ha q hq
      exact ⟨x,(hm x).mpr (hx.symm ▸ hq),hx⟩
  rw [← he,Finset.card_image_of_injective _ hf]

theorem rankSixChart_card (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (S : Set (PauliLabel 4))
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q) : (rankSixChart B S).card = (omittedLabels S).card := by
  apply omission_chart_card _ _ _ (rankSixChartLabel_injective B) (rankSixChart_mem B S)
  intro q hq
  obtain ⟨p,z,rfl⟩ := hform q hq
  refine ⟨(rankSixPhysicalEquiv B).symm (p,z),?_⟩
  unfold rankSixChartLabel
  rw [Equiv.apply_symm_apply]

theorem rankSixChart_no_four_aux (P : SixVector → SixVector → ZMod 2) (T : Finset SixFibreLabel)
    (S : Set (PauliLabel 4)) (f : SixFibreLabel ↪ PauliLabel 4)
    (hm : ∀ q ∈ T, f q ∉ S) (hp : ∀ q r, commutationPairing (f q) (f r) = P q.1 r.1)
    (hn : ¬ ∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ i, f i ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ¬ sixMatchingFour P T := by
  rintro ⟨g,hg,hg'⟩
  let e : Fin 4 × Bool ↪ PauliLabel 4 := g.trans f
  apply hn
  refine ⟨e,?_,?_⟩
  · intro i
    exact hm (g i) (hg i)
  · intro i
    change commutationPairing (f (g (i,false))) (f (g (i,true))) ≠ 0
    rw [hp]
    exact hg' i

theorem rankSixChart_no_four (B : Module.Basis (Fin 6) (ZMod 2) (BinaryPauli 3)) (S : Set (PauliLabel 4))
    (hn : ¬ ∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ i, f i ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ¬ sixMatchingFour (rankSixChartPairing B) (rankSixChart B S) := by
  refine rankSixChart_no_four_aux _ _ S ⟨rankSixChartLabel B,rankSixChartLabel_injective B⟩
    (fun q => (rankSixChart_mem B S q).mp) (rankSixChartLabel_pairing B) hn

end PauliTomography

#print axioms PauliTomography.exists_active_basis_for_rank_six
#print axioms PauliTomography.rankSixChart_no_four
