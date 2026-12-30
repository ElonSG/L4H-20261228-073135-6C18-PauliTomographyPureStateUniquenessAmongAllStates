import RankSixTutteComponents
import RankSixCensusBridge
import RankSixCensusSearch
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open Finset Matrix Module
open LinearMap (BilinForm)

namespace PauliTomography

private theorem orthogonal_edge_card
    (B : BilinForm (ZMod 2) SixVector) (hB : B.Nondegenerate) (hSym : B.IsSymm)
    (hAlt : ∀ x, B x x = 0)
    (W : Submodule (ZMod 2) SixVector) (hIso : W ≤ B.orthogonal W)
    (m : ℕ) (f : Fin m × Bool → SixVector)
    (hf : ∀ i, f i ∈ B.orthogonal W)
    (hEdge : ∀ i, B (f (i,false)) (f (i,true)) ≠ 0)
    (hCross : ∀ i j : Fin m, i ≠ j → ∀ a b, B (f (i,a)) (f (j,b)) = 0) :
    finrank (ZMod 2) W + m ≤ 3 := by
  classical
  let other (i : Fin m × Bool) : Fin m × Bool := (i.1,!i.2)
  have hOther (i : Fin m × Bool) : B (f i) (f (other i)) ≠ 0 := by
    rcases i with ⟨i,b⟩
    cases b
    · exact hEdge i
    · exact fun h => hEdge i (hSym.eq_iff.mp h)
  have hVan (i j : Fin m × Bool) (hij : j ≠ i) : B (f j) (f (other i)) = 0 := by
    by_cases h : j.1 = i.1
    · have h' : j = other i := by
        rcases i with ⟨i,a⟩
        rcases j with ⟨j,b⟩
        dsimp at h
        subst j
        cases a <;> cases b <;> simp_all [other]
      rw [h']
      exact hAlt _
    · exact hCross j.1 i.1 h j.2 (!i.2)
  have hSum (g : Fin m × Bool → ZMod 2)
      (h : (∑ i, g i • f i) ∈ W) (i : Fin m × Bool) : g i = 0 := by
    have hz : B (∑ j, g j • f j) (f (other i)) = 0 := hf (other i) _ h
    rw [BilinForm.sum_left] at hz
    simp_rw [BilinForm.smul_left] at hz
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hVan i j hj,mul_zero]) (by simp)] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hOther i)
  have hInd : LinearIndependent (ZMod 2) f :=
    Fintype.linearIndependent_iff.mpr (fun g hg i => hSum g (hg.symm ▸ W.zero_mem) i)
  let U := Submodule.span (ZMod 2) (Set.range f)
  have hU : U ≤ B.orthogonal W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)
  have hInf : W ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx.2
    have he (i : Fin m × Bool) := hSum g (hg.symm ▸ hx.1) i
    simpa only [he,zero_smul,Finset.sum_const_zero] using hg.symm
  have hu : finrank (ZMod 2) U = m*2 := by
    rw [finrank_span_eq_card hInd,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have hFin : finrank (ZMod 2) SixVector = 6 := by simp [SixVector]
  have hO := B.finrank_orthogonal hB W
  rw [hFin] at hO
  have hSup := Submodule.finrank_mono (sup_le hIso hU)
  have hRank := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hInf,finrank_bot,add_zero,hu] at hRank
  rw [hRank,hO] at hSup
  omega


private theorem singleton_fibre_card {V : Type*} [Finite V]
    (q : V ↪ SixFibreLabel) (S : Set V) (W : Submodule (ZMod 2) SixVector)
    (hW : ∀ x ∈ S, (q x).1 ∈ W) (h0 : ∀ x ∈ S, (q x).1 ≠ 0) :
    S.ncard ≤ 2 * (2 ^ finrank (ZMod 2) W - 1) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype W := Fintype.ofFinite W
  let f (x : S) : {w : W // w ≠ 0} × ZMod 2 :=
    (⟨⟨(q x).1, hW x x.property⟩,fun h => h0 x x.property
      (congrArg Subtype.val h)⟩,(q x).2)
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext (q.injective _)
    exact Prod.ext (congrArg (fun p : {w : W // w ≠ 0} × ZMod 2 => p.1.val.val) he)
      (congrArg (fun p : {w : W // w ≠ 0} × ZMod 2 => p.2) he)
  have hc := Fintype.card_le_of_injective f hinj
  rw [← Nat.card_eq_fintype_card (α := S),Nat.card_coe_set_eq,Fintype.card_prod,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq, ZMod.card,
    Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,mul_comm] at hc
  exact hc

private theorem rankSix_graph_from_pairing
    (B : BilinForm (ZMod 2) SixVector) (hSym : B.IsSymm) (hAlt : ∀ x, B x x = 0)
    (F : Finset SixFibreLabel) :
    ∃ G : SimpleGraph F, ∀ a b, G.Adj a b ↔ B a.val.1 b.val.1 ≠ 0 := by
  refine ⟨⟨fun a b => B a.val.1 b.val.1 ≠ 0, ?_, ?_⟩,fun _ _ => Iff.rfl⟩
  · constructor
    exact fun _ _ h he => h (hSym.eq_iff.mp he)
  · constructor
    exact fun a h => h (hAlt a.val.1)

/-- The noncentral omissions admit one of four small enumeration
regions. The numbers constrain the labels in the singleton span and
the labels outside its orthogonal complement. -/
def RankSixTutteRegion (B : BilinForm (ZMod 2) SixVector) (E : Finset SixFibreLabel) : Prop :=
  ∃ W : Submodule (ZMod 2) SixVector, W ≤ B.orthogonal W ∧
    let F := rankSixCoreOmissions ∪ E
    let inside := {q ∈ (F : Set SixFibreLabel) | q.1 ∈ W}.ncard
    let outside := {q ∈ (F : Set SixFibreLabel) | q.1 ∉ B.orthogonal W}.ncard
    let outsideExtra := {q ∈ (E : Set SixFibreLabel) | q.1 ∉ B.orthogonal W}.ncard
    (finrank (ZMod 2) W = 2 ∧
      ((outside ≤ 2 ∧ inside ≥ 5 ∧ outsideExtra = 0) ∨
        (outside ≤ 3 ∧ inside ≥ 6 ∧ outsideExtra ≤ 1))) ∨
    (finrank (ZMod 2) W = 3 ∧ outsideExtra ≤ 1 ∧
      ((outside ≤ 3 ∧ inside ≥ 9) ∨ (outside ≤ 4 ∧ inside ≥ 8)))

set_option maxHeartbeats 1000000 in
theorem rankSix_tutte_region
    (B : BilinForm (ZMod 2) SixVector) (hB : B.Nondegenerate) (hSym : B.IsSymm)
    (hAlt : ∀ x, B x x = 0) (E : Finset SixFibreLabel)
    (hE : E.card = 6) (h0 : ∀ q ∈ E, q.1 ≠ 0) (hDisjoint : Disjoint E rankSixCoreOmissions)
    (hNo : ¬ RankSixHasFivePairs (fun x y => B x y) (insert (0,1) (rankSixCoreOmissions ∪ E))) :
    RankSixTutteRegion B E := by
  classical
  let C := rankSixCoreOmissions
  let F := C ∪ E
  have hF : F.card = 12 := by
    rw [Finset.card_union_of_disjoint hDisjoint.symm,rankSixCoreOmissions_card,hE]
  have hCore (i : Fin 6) : (sixUnit i,0) ∈ F :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hNonzero (q : F) : q.val.1 ≠ 0 := by
    rcases mem_union.mp q.property with h | h
    · obtain ⟨i,_,he⟩ := mem_image.mp h
      exact (congrArg Prod.fst he) ▸ unit_nonzero i
    · exact h0 _ h
  obtain ⟨G,hEdge⟩ := rankSix_graph_from_pairing B hSym hAlt F
  have hNoG : ¬ ∃ f : Fin 5 × Bool ↪ F, ∀ i, G.Adj (f (i,false)) (f (i,true)) := by
    rintro ⟨f,hf⟩
    exact hNo ⟨f.trans ⟨Subtype.val,Subtype.val_injective⟩,
      fun t => mem_insert_of_mem (f t).property,fun i => (hEdge _ _).mp (hf i)⟩
  have hcF : Fintype.card F = 12 := by simpa using hF
  obtain ⟨D,S,m,hD,hDS,hLower,hUpper,hIsolated,f,hf,hPair,hCross⟩ :=
    rankSix_exists_component_defect G hcF hNoG
  let W := Submodule.span (ZMod 2) (Set.range (fun x : S => x.val.val.1))
  have hWS (x : F) (hx : x ∈ S) : x.val.1 ∈ W := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  have hOrtho (y : F) (hy : y ∉ D) : y.val.1 ∈ B.orthogonal W := by
    rw [BilinForm.mem_orthogonal_iff]
    intro z hz
    have hker : W ≤ LinearMap.ker (B.flip y.val.1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,rfl⟩
      exact not_ne_iff.mp (fun h => hIsolated x x.property y hy ((hEdge _ _).mpr h))
    exact hker hz
  have hIso : W ≤ B.orthogonal W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact hOrtho x (fun hd => Set.disjoint_left.mp hDS hd x.property)
  have hDim : finrank (ZMod 2) W + m ≤ 3 :=
    orthogonal_edge_card B hB hSym hAlt W hIso m (fun i => (f i).val.1)
      (fun i => hOrtho (f i) (hf i)) (fun i => (hEdge _ _).mp (hPair i))
      (fun i j hij a b => not_ne_iff.mp (fun h => hCross i j hij a b ((hEdge _ _).mpr h)))
  have hScard := singleton_fibre_card (⟨Subtype.val,Subtype.val_injective⟩ : F ↪ SixFibreLabel)
    S W hWS (fun x _ => hNonzero x)
  let K := {i : Fin 6 | (⟨(sixUnit i,0),hCore i⟩ : F) ∉ D}
  let d := 6 - K.ncard
  let _ : Fintype K := Fintype.ofFinite K
  let kept (i : K) : SixVector := sixUnit i.val
  have hKept : LinearIndependent (ZMod 2) kept := by
    simpa only [kept, Function.comp_def, Pi.basisFun_apply, sixUnit] using
      (Pi.basisFun (ZMod 2) (Fin 6)).linearIndependent.comp (fun i : K => i.val) Subtype.val_injective
  let U := Submodule.span (ZMod 2) (Set.range kept)
  have hU : U ≤ B.orthogonal W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hOrtho ⟨(kept i,0),hCore i.val⟩ i.property
  have hu : finrank (ZMod 2) U = K.ncard := by
    rw [finrank_span_eq_card hKept,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hAmbient : finrank (ZMod 2) SixVector = 6 := by simp [SixVector]
  have hOrth : finrank (ZMod 2) (B.orthogonal W) = 6 - finrank (ZMod 2) W := by
    rw [B.finrank_orthogonal hB W,hAmbient]
  have hRank : finrank (ZMod 2) W ≤ d := by
    have h := Submodule.finrank_mono hU
    rw [hu,hOrth] at h
    dsimp [d]
    omega
  have hDcore : d = (D ∩ {x : F | x.val ∈ C}).ncard := by
    have hComp : Kᶜ.ncard = d := by rw [Set.ncard_compl]; norm_num [d]
    let e : ↥(Kᶜ) ≃ ↥(D ∩ {x : F | x.val ∈ C}) :=
      Equiv.ofBijective (fun i => ⟨⟨(sixUnit i.val,0),hCore i.val⟩,
        Classical.not_not.mp i.property,
        (show (sixUnit i.val,0) ∈ C from mem_image_of_mem _ (mem_univ _))⟩) (by
        constructor
        · intro a b he
          exact Subtype.ext (unit_injective (congrArg (fun x => x.val.val.1) he))
        · intro x
          have hx : x.val.val ∈ C := x.property.2
          obtain ⟨i,_,hi⟩ := mem_image.mp hx
          have hv : (⟨(sixUnit i,0),hCore i⟩ : F) = x.val := Subtype.ext hi
          refine ⟨⟨i,?_⟩,Subtype.ext hv⟩
          change ¬ ((⟨(sixUnit i,0),hCore i⟩ : F) ∉ D)
          exact fun h => h (hv.symm ▸ x.property.1))
    rw [← hComp,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  have hDextra : d + (D ∩ {x : F | x.val ∈ E}).ncard = D.ncard := by
    have he : (D ∩ {x : F | x.val ∈ C}) ∪ (D ∩ {x : F | x.val ∈ E}) = D := by
      ext x
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx
        rcases mem_union.mp x.property with h | h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr ⟨hx,h⟩
    have hd : Disjoint (D ∩ {x : F | x.val ∈ C}) (D ∩ {x : F | x.val ∈ E}) := by
      exact Set.disjoint_left.mpr (fun _ hC hE' => Finset.disjoint_left.mp hDisjoint hE'.2 hC.2)
    rw [hDcore,← Set.ncard_union_eq hd,he]
  have hRankD : finrank (ZMod 2) W ≤ D.ncard := by omega
  let inside := {q ∈ (F : Set SixFibreLabel) | q.1 ∈ W}.ncard
  let outside := {q ∈ (F : Set SixFibreLabel) | q.1 ∉ B.orthogonal W}.ncard
  let outsideExtra := {q ∈ (E : Set SixFibreLabel) | q.1 ∉ B.orthogonal W}.ncard
  have hIn : S.ncard ≤ inside := by
    apply Set.ncard_le_ncard_of_injOn (fun x : F => x.val)
    · intro x hx
      exact ⟨x.property,hWS x hx⟩
    · exact Subtype.val_injective.injOn
  have hOut : outside ≤ D.ncard := by
    dsimp only [outside]
    let f (q : {q ∈ (F : Set SixFibreLabel) | q.1 ∉ B.orthogonal W}) : D :=
      ⟨⟨q.val,q.property.1⟩,Classical.not_not.mp (fun h => q.property.2 (hOrtho ⟨q.val,q.property.1⟩ h))⟩
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f (fun _ _ he =>
      Subtype.ext (congrArg (fun x : D => x.val.val) he))
  have hOutExtra : outsideExtra ≤ (D ∩ {x : F | x.val ∈ E}).ncard := by
    dsimp only [outsideExtra]
    let f (q : {q ∈ (E : Set SixFibreLabel) | q.1 ∉ B.orthogonal W}) :
        ↥(D ∩ {x : F | x.val ∈ E}) :=
      let x : F := ⟨q.val,mem_union_right _ q.property.1⟩
      ⟨x,⟨Classical.not_not.mp (fun h => q.property.2 (hOrtho x h)),q.property.1⟩⟩
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f (fun _ _ he =>
      Subtype.ext (congrArg (fun x : ↥(D ∩ {x : F | x.val ∈ E}) => x.val.val) he))
  refine ⟨W,hIso,?_⟩
  change (finrank (ZMod 2) W = 2 ∧
      ((outside ≤ 2 ∧ inside ≥ 5 ∧ outsideExtra = 0) ∨
        (outside ≤ 3 ∧ inside ≥ 6 ∧ outsideExtra ≤ 1))) ∨
    (finrank (ZMod 2) W = 3 ∧ outsideExtra ≤ 1 ∧
      ((outside ≤ 3 ∧ inside ≥ 9) ∨ (outside ≤ 4 ∧ inside ≥ 8)))
  have hCases : finrank (ZMod 2) W = 0 ∨ finrank (ZMod 2) W = 1 ∨
    finrank (ZMod 2) W = 2 ∨ finrank (ZMod 2) W = 3 := by omega
  rcases hCases with hr | hr | hr | hr
  · rw [hr] at hScard
    norm_num at hScard
    omega
  · rw [hr] at hScard
    norm_num at hScard
    omega
  · rw [hr] at hScard
    norm_num at hScard
    exact Or.inl ⟨hr,by
      by_cases h : D.ncard = 2
      · exact Or.inl ⟨by omega,by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega,by omega⟩⟩
  · have hEq : B.orthogonal W = W := by
      exact (Submodule.eq_of_le_of_finrank_le hIso (by rw [hOrth,hr])).symm
    have hin : 12 - D.ncard ≤ inside := by
      have hCard : Dᶜ.ncard = 12 - D.ncard := by
        rw [Set.ncard_compl,Nat.card_eq_fintype_card,hcF]
      rw [← hCard]
      apply Set.ncard_le_ncard_of_injOn (fun x : F => x.val)
      · intro x hx
        exact ⟨x.property,hEq ▸ hOrtho x hx⟩
      · exact Subtype.val_injective.injOn
    exact Or.inr ⟨hr,by omega,by
      by_cases h : D.ncard = 3
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩⟩


/-- The decoded census pairing as a bilinear form over the six active coordinates. -/
def rankSixCensusBilin (code : Nat) : BilinForm (ZMod 2) SixVector :=
  (rankSixCensusMatrix code).toBilin'

theorem rankSixCensusBilin_apply (code : Nat) (a b : SixVector) :
    rankSixCensusBilin code a b = rankSixCensusPair code a b :=
  Matrix.toBilin'_apply _ _ _

private theorem rankSixCensusMatrix_symm (code : Nat) (i j : Fin 6) :
    rankSixCensusMatrix code i j = rankSixCensusMatrix code j i := by
  simp only [rankSixCensusMatrix,min_comm,max_comm,eq_comm (b := j)]

private theorem rankSixCensusBilin_alt (code : Nat) (x : SixVector) :
    rankSixCensusBilin code x x = 0 := by
  rw [rankSixCensusBilin_apply,rankSixCensusPair,← Finset.sum_product' (univ : Finset (Fin 6))
    (univ : Finset (Fin 6)) (fun i j => x i * rankSixCensusMatrix code i j * x j)]
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ => by simp) (fun _ => rfl)
  · rintro ⟨i,j⟩
    simp only [Prod.swap,rankSixCensusMatrix_symm code j i]
    have h : x j * rankSixCensusMatrix code i j * x i =
        x i * rankSixCensusMatrix code i j * x j := by ring
    rw [h]
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
  · rintro ⟨i,j⟩ h he
    have hij : j = i := congrArg Prod.fst he
    subst j
    exact h (by simp [rankSixCensusMatrix])

/-- The matching-five hypothesis in the normalized census implies one
of the four enumeration regions. -/
theorem rankSix_census_tutte_region (code : Nat) (hDet : (rankSixCensusMatrix code).det ≠ 0)
    (E : Finset SixFibreLabel) (hE : E.card = 6) (h0 : ∀ q ∈ E, q.1 ≠ 0)
    (hDisjoint : Disjoint E rankSixCoreOmissions)
    (hNo : ¬ RankSixHasFivePairs (rankSixCensusPair code) (insert (0,1) (rankSixCoreOmissions ∪ E))) :
    RankSixTutteRegion (rankSixCensusBilin code) E := by
  have hB := BilinForm.nondegenerate_toBilin'_of_det_ne_zero' (rankSixCensusMatrix code) hDet
  have hSym : (rankSixCensusBilin code).IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.ext (fun i j => rankSixCensusMatrix_symm code j i))
  apply rankSix_tutte_region (rankSixCensusBilin code) hB hSym (rankSixCensusBilin_alt code) E hE h0 hDisjoint
  simpa only [rankSixCensusBilin_apply] using hNo

end PauliTomography

#print axioms PauliTomography.rankSix_census_tutte_region
