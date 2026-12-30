import ThreePairTutteCover
import ThreePairLagrangianFrequency
import RetainedCentreThirteen
import ThirteenOmissionRank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projection

set_option maxRecDepth 1024

open Matrix Finset Unitary

namespace PauliTomography

private abbrev ActiveDirection := BinaryPauli 3
private abbrev ActiveFibre := ActiveDirection × ZMod 2

private def physicalFibre3 (x : ActiveFibre) : PauliLabel 4 :=
  threeActiveCentralLabel ((frozenBinaryEquiv 3).symm x.1) (rankSixCentralEquiv.symm x.2)

private theorem physicalFibre3_inj : Function.Injective physicalFibre3 := by
  intro a b h
  have h' := threeActiveCentralLabel_injective
    (a₁ := ((frozenBinaryEquiv 3).symm a.1,rankSixCentralEquiv.symm a.2))
    (a₂ := ((frozenBinaryEquiv 3).symm b.1,rankSixCentralEquiv.symm b.2)) h
  exact Prod.ext ((frozenBinaryEquiv 3).symm.injective (congrArg Prod.fst h'))
    (rankSixCentralEquiv.symm.injective (congrArg Prod.snd h'))

private theorem physicalFibre3_pairing (x y : ActiveFibre) :
    commutationPairing (physicalFibre3 x) (physicalFibre3 y) = frozenBinaryPairing x.1 y.1 := by
  unfold physicalFibre3
  rw [threeActiveCentralLabel_pairing,commutationPairing_eq_binary,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]

private noncomputable def noncentralSupport (S : Set (PauliLabel 4)) : Finset ActiveFibre := by
  classical
  exact univ.filter fun x => x.1 ≠ 0 ∧ physicalFibre3 x ∉ S

private theorem support_mem {S : Set (PauliLabel 4)} {x : ActiveFibre} :
    x ∈ noncentralSupport S ↔ x.1 ≠ 0 ∧ physicalFibre3 x ∉ S := by
  classical
  simp [noncentralSupport]

private theorem identity_or_centre {x : ActiveFibre} (h : x.1 = 0) :
    physicalFibre3 x = (0 : PauliLabel 4) ∨ physicalFibre3 x = threeActiveCentralLabel 0 1 := by
  rcases x with ⟨p,z⟩
  change p = 0 at h
  subst p
  exact (show ∀ z : ZMod 2,
    physicalFibre3 (0,z) = (0 : PauliLabel 4) ∨
    physicalFibre3 (0,z) = threeActiveCentralLabel 0 1 by decide) z

private theorem centre_outside_image (S : Set (PauliLabel 4)) :
    threeActiveCentralLabel 0 1 ∉ (noncentralSupport S).image physicalFibre3 := by
  classical
  rintro hx
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hx
  have hz : physicalFibre3 (0,1) = threeActiveCentralLabel 0 1 := rfl
  exact (support_mem.mp hx).1 (congrArg Prod.fst (physicalFibre3_inj (he.trans hz.symm)))

private theorem noncentral_support_card {S : Set (PauliLabel 4)}
    (hcard : (omittedLabels S).card = 13)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcentre : threeActiveCentralLabel 0 1 ∉ S) (hI : (0 : PauliLabel 4) ∈ S) :
    (noncentralSupport S).card = 12 := by
  classical
  let c := threeActiveCentralLabel 0 1
  have hEq : omittedLabels S = insert c ((noncentralSupport S).image physicalFibre3) := by
    ext q
    rw [mem_omittedLabels,Finset.mem_insert,Finset.mem_image]
    constructor
    · intro hq
      obtain ⟨p,b,rfl⟩ := hform q hq
      let x : ActiveFibre := (frozenBinaryEquiv 3 p,rankSixCentralEquiv b)
      have he : physicalFibre3 x = threeActiveCentralLabel p b := by
        simp [physicalFibre3,x]
      by_cases hz : x.1 = 0
      · rcases identity_or_centre hz with h | h
        · exact (hq (he.symm ▸ (h.symm ▸ hI))).elim
        · exact Or.inl (he.symm.trans h)
      · exact Or.inr ⟨x,support_mem.mpr ⟨hz,he.symm ▸ hq⟩,he⟩
    · rintro (rfl | ⟨x,hx,rfl⟩)
      · exact hcentre
      · exact (support_mem.mp hx).2
  rw [hEq,Finset.card_insert_of_notMem (centre_outside_image S),
    Finset.card_image_of_injective _ physicalFibre3_inj] at hcard
  omega

private def anticommutationGraph {T : Finset ActiveFibre} : SimpleGraph T where
  Adj x y := frozenBinaryPairing x.val.1 y.val.1 ≠ 0
  symm := ⟨fun x y h => by rwa [frozenBinaryPairing_symm]⟩
  loopless := ⟨fun x h => h (frozenBinaryPairing_diag x.val.1)⟩

private theorem active_noncentral_basis {S : Set (PauliLabel 4)}
    (hrank : (omittedCommutationMatrix S).rank = 6)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q) :
    ∃ B : Module.Basis (Fin 6) (ZMod 2) ActiveDirection,
      ∀ i, ∃ x ∈ noncentralSupport S, x.1 = B i := by
  obtain ⟨B,d,_,hm,_⟩ := exists_active_basis_for_rank_six hrank hform
  refine ⟨B,fun i => ⟨(B i,rankSixCentralEquiv (d i)),support_mem.mpr ⟨B.ne_zero i,?_⟩,rfl⟩⟩
  simpa [physicalFibre3] using hm i

private theorem pairing_eq_of_binary_nonzero_iff {a b : ZMod 2} (h : a ≠ 0 ↔ b ≠ 0) : a = b :=
  (show ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) a b h

private theorem active_direction_ext_of_basis {S : Set (PauliLabel 4)}
    (B : Module.Basis (Fin 6) (ZMod 2) ActiveDirection)
    (hB : ∀ i, ∃ x ∈ noncentralSupport S, x.1 = B i) (a b : ActiveDirection)
    (h : ∀ x ∈ noncentralSupport S, frozenBinaryPairing a x.1 = frozenBinaryPairing b x.1) : a = b := by
  have hEq : binaryPairingLinear a = binaryPairingLinear b := by
    apply B.ext
    intro i
    obtain ⟨x,hx,he⟩ := hB i
    exact he ▸ h x hx
  by_contra hab
  have han : a - b ≠ 0 := sub_ne_zero.mpr hab
  obtain ⟨x,hx⟩ := frozenBinaryPairing_nondegenerate (a-b) han
  have he := LinearMap.congr_fun hEq x
  change frozenBinaryPairing a x = frozenBinaryPairing b x at he
  rw [frozenBinaryPairing_symm,sub_eq_add_neg,frozenBinaryPairing_add_right,
    show frozenBinaryPairing x (-b) = -frozenBinaryPairing x b from map_neg (binaryPairingLinear x) b,
    frozenBinaryPairing_symm x a,frozenBinaryPairing_symm x b,he,add_neg_cancel] at hx
  exact zero_ne_one hx

private theorem noncentral_support_has_lagrangian {S : Set (PauliLabel 4)}
    (hrank : (omittedCommutationMatrix S).rank = 6)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hcard : (noncentralSupport S).card = 12)
    (hNo : ¬ ∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ∃ A : Finset ActiveFibre, A ⊆ noncentralSupport S ∧ A.card = 9 ∧
      ∀ a ∈ A, ∀ b ∈ A, frozenBinaryPairing a.1 b.1 = 0 := by
  classical
  let T := noncentralSupport S
  let G : SimpleGraph T := anticommutationGraph
  have hn : Fintype.card T = 12 := by rw [Fintype.card_coe,hcard]
  have hnop : ¬ ∃ f : Fin 4 × Bool ↪ T, ∀ i, G.Adj (f (i,false)) (f (i,true)) := by
    rintro ⟨f,hp⟩
    let v := f.trans ((Function.Embedding.subtype _).trans ⟨physicalFibre3,physicalFibre3_inj⟩)
    apply hNo
    refine ⟨v,fun i => (support_mem.mp (f i).property).2,fun i => ?_⟩
    change commutationPairing (physicalFibre3 (f (i,false)).val) (physicalFibre3 (f (i,true)).val) ≠ 0
    rw [physicalFibre3_pairing]
    exact hp i
  obtain ⟨B,hB⟩ := active_noncentral_basis hrank hform
  let colour (x : T) := decide (x.val.2 = 1)
  have rows (x y : T) (h : ∀ v, G.Adj x v ↔ G.Adj y v) (hc : colour x = colour y) : x = y := by
    apply Subtype.ext
    apply Prod.ext
    · apply active_direction_ext_of_basis B hB
      intro p hp
      exact pairing_eq_of_binary_nonzero_iff (h ⟨p,hp⟩)
    · change decide (x.val.2 = 1) = decide (y.val.2 = 1) at hc
      exact (show ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b by decide) _ _ hc
  have hNon (a : T) : ∃ b, G.Adj a b := by
    by_contra! he
    have hzero : a.val.1 = 0 := by
      apply active_direction_ext_of_basis B hB
      intro x hx
      have he' := he ⟨x,hx⟩
      have hz : frozenBinaryPairing a.val.1 x.1 = 0 := not_not.mp he'
      rw [hz,frozenBinaryPairing_symm]
      exact (binaryPairingLinear x.1).map_zero.symm
    exact (support_mem.mp a.property).1 hzero
  obtain ⟨A,hA,hI⟩ := matching_three_independent_nine G hn hnop colour rows hNon
  let A' := A.toFinset.map (Function.Embedding.subtype fun x => x ∈ T)
  have hA' : A'.card = 9 := by simpa [A',Set.ncard_eq_toFinset_card'] using hA
  refine ⟨A',?_,hA',?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro x hx y hy
    obtain ⟨x,hx',rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,hy',rfl⟩ := Finset.mem_map.mp hy
    exact not_not.mp (hI x (Set.mem_toFinset.mp hx') y (Set.mem_toFinset.mp hy'))

private def directionSpan (A : Finset ActiveFibre) : Submodule (ZMod 2) ActiveDirection :=
  Submodule.span (ZMod 2) (Prod.fst '' (A : Set ActiveFibre))

private theorem mem_directionSpan {A : Finset ActiveFibre} {a : ActiveFibre} (ha : a ∈ A) :
    a.1 ∈ directionSpan A := Submodule.subset_span ⟨a,ha,rfl⟩

private theorem isotropic_directionSpan (A : Finset ActiveFibre)
    (hA : ∀ x ∈ A, ∀ y ∈ A, frozenBinaryPairing x.1 y.1 = 0) :
    directionSpan A ≤ (pauliBilinForm 3).orthogonal (directionSpan A) := by
  apply Submodule.span_le.mpr
  rintro p ⟨a,ha,rfl⟩ q hq
  have hp : directionSpan A ≤ (binaryPairingLinear a.1).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact hA a ha b hb
  rw [pauliBilinForm_apply,frozenBinaryPairing_symm]
  exact hp hq

private theorem dimension_three_of_nine_commuting (A : Finset ActiveFibre) (hA : A.card = 9)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, frozenBinaryPairing a.1 b.1 = 0) :
    Module.finrank (ZMod 2) (directionSpan A) = 3 := by
  classical
  let W := directionSpan A
  have hIso := Submodule.finrank_mono (isotropic_directionSpan A hcomm)
  rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 3),binary_finrank] at hIso
  change Module.finrank (ZMod 2) W ≤ 6 - Module.finrank (ZMod 2) W at hIso
  let f (x : A) : W × ZMod 2 := (⟨x.val.1,mem_directionSpan x.property⟩,x.val.2)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun a : W × ZMod 2 => a.1.val) h)
      (congrArg (fun a : W × ZMod 2 => a.2) h)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,hA,Fintype.card_prod,Module.card_eq_pow_finrank (K := ZMod 2),
    show Fintype.card (ZMod 2) = 2 by decide] at hc
  change Module.finrank (ZMod 2) W = 3
  have hdim : 3 ≤ Module.finrank (ZMod 2) W := by
    by_contra! h
    have he : 2 ^ Module.finrank (ZMod 2) W ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

private theorem span_eq_top_of_noncentral_basis {S : Set (PauliLabel 4)}
    (B : Module.Basis (Fin 6) (ZMod 2) ActiveDirection)
    (hB : ∀ i, ∃ x ∈ noncentralSupport S, x.1 = B i) :
    directionSpan (noncentralSupport S) = ⊤ := by
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx,he⟩ := hB i
  exact he ▸ mem_directionSpan hx

private theorem leftover_complement {S : Set (PauliLabel 4)}
    (B : Module.Basis (Fin 6) (ZMod 2) ActiveDirection)
    (hB : ∀ i, ∃ x ∈ noncentralSupport S, x.1 = B i)
    (A : Finset ActiveFibre) (hsub : A ⊆ noncentralSupport S)
    (hA : A.card = 9) (hT : (noncentralSupport S).card = 12)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, frozenBinaryPairing a.1 b.1 = 0) :
    let J := noncentralSupport S \ A
    ∃ C : Module.Basis J (ZMod 2) (directionSpan J),
      IsCompl (directionSpan A) (directionSpan J) ∧ ∀ x : J, (C x).val = x.val.1 := by
  classical
  let J := noncentralSupport S \ A
  let W := directionSpan A
  let Q := directionSpan J
  have hJ : J.card = 3 := by
    unfold J
    rw [Finset.card_sdiff_of_subset hsub,hT,hA]
  let p (a : J) : ActiveDirection := a.val.1
  have hp : Set.range p = Prod.fst '' (J : Set ActiveFibre) := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  have hQ : Module.finrank (ZMod 2) Q ≤ 3 := by
    have h := finrank_range_le_card (R := ZMod 2) p
    rwa [Set.finrank,hp,Fintype.card_coe,hJ] at h
  have hW := dimension_three_of_nine_commuting A hA hcomm
  change Module.finrank (ZMod 2) W = 3 at hW
  have htop : W ⊔ Q = ⊤ := by
    apply top_unique
    rw [← span_eq_top_of_noncentral_basis B hB]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    by_cases hmem : a ∈ A
    · have hle : W ≤ W ⊔ Q := le_sup_left
      exact hle (mem_directionSpan hmem)
    · have hle : Q ≤ W ⊔ Q := le_sup_right
      exact hle (mem_directionSpan (Finset.mem_sdiff.mpr ⟨ha,hmem⟩ : a ∈ J))
  have hsize := Submodule.finrank_sup_add_finrank_inf_eq W Q
  rw [htop,finrank_top,binary_finrank,hW] at hsize
  have hQeq : Module.finrank (ZMod 2) Q = 3 := by omega
  have hmeet : W ⊓ Q = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hC : LinearIndependent (ZMod 2) p := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_coe,hJ,hp]
    exact hQeq.symm
  have hSpan : Submodule.span (ZMod 2) (Set.range p) = Q := congrArg (Submodule.span (ZMod 2)) hp
  let C : Module.Basis J (ZMod 2) Q := hSpan ▸ Module.Basis.span hC
  have hCApply (x : J) : (C x).val = x.val.1 := by
    have H (P : Submodule (ZMod 2) ActiveDirection) (he : Submodule.span (ZMod 2) (Set.range p) = P) :
        ((he ▸ Module.Basis.span hC : Module.Basis J (ZMod 2) P) x).val = p x := by
      subst P
      simp
    exact H Q hSpan
  exact ⟨C,⟨disjoint_iff.mpr hmeet,codisjoint_iff.mpr htop⟩,hCApply⟩

private def lagrangianDotLinear (z : LagrangianBits) : LagrangianBits →ₗ[ZMod 2] ZMod 2 where
  toFun a := lagrangianDot z a
  map_add' _ _ := by simp [lagrangianDot,mul_add,Finset.sum_add_distrib]
  map_smul' a _ := by
    simp only [lagrangianDot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem binary_ne_add_one (x : ZMod 2) : x ≠ x+1 :=
  (show ∀ x : ZMod 2, x ≠ x+1 by decide) x

private theorem physical_frequency_not_one_positive {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1)
    (hR : 2 < H.rank) (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (L : ActiveDirection →ₗ[ZMod 2] ZMod 2)
    (hGood : let T := threeActiveFrequencySupport S L
      T.card ≤ 4 ∧ (T.card < 4 ∨ (∑ p ∈ T, frozenBinaryEquiv 3 p) ≠ 0)) : False := by
  classical
  let T := threeActiveFrequencySupport S L
  obtain ⟨K,hK,ht,hPk,a,ha⟩ := three_active_frequency_aggregate hH hpos hR hform L
  let W := T.filter (fun p => a p ≠ 0)
  have hW : K = ∑ p ∈ W, (a p : ℂ) • pauliObservable p := by
    rw [ha]
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun p hP hN => ?_)).symm
    have hz : a p = 0 := by by_contra h; exact hN (Finset.mem_filter.mpr ⟨hP,h⟩)
    simp [hz]
  have hC : W.card ≤ 4 := (Finset.card_filter_le _ _).trans hGood.1
  have hN (p : PauliLabel 3) (hp : p ∈ W) : a p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hI : (0 : PauliLabel 3) ∉ W := by
    intro h
    exact ((Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1) rfl
  obtain ⟨hFour,_,_,hSum⟩ := three_active_small_support_forces_affine_quartet W a hK hW ht hPk hC hI hN
  have hEqual : W = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hFour.symm ▸ hGood.1)
  rw [hEqual] at hFour hSum
  rcases hGood.2 with h | h
  · change T.card < 4 at h
    omega
  · exact h hSum

private theorem not_udp_of_physical_quartet {S : Set (PauliLabel 4)}
    (T : Finset (PauliLabel 3)) (hcard : T.card = 4)
    (hSum : (∑ p ∈ T, frozenBinaryEquiv 3 p) = 0)
    (hComplete : ∀ p ∈ T, p ∈ threeActiveComplete S)
    (hComm : ∀ p ∈ T, ∀ q ∈ T, commutationPairing p q = 0) : ¬ pauliUDP S := by
  classical
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hcard)).symm
  let p (i : Fin 4) := (e i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hm (i : Fin 4) : p i ∈ T := (e i).property
  have hsum := e.sum_comp (fun x : T => frozenBinaryEquiv 3 x.val)
  rw [Finset.sum_coe_sort,hSum] at hsum
  change (∑ i, frozenBinaryEquiv 3 (p i)) = 0 at hsum
  have hfour : (∑ i : Fin 4, frozenBinaryEquiv 3 (p i)) =
      frozenBinaryEquiv 3 (p 0) + frozenBinaryEquiv 3 (p 1) +
      frozenBinaryEquiv 3 (p 2) + frozenBinaryEquiv 3 (p 3) := by
    simp only [Fin.sum_univ_succ]
    abel
  rw [hfour] at hsum
  have hAdd : pauliLabelAdd (pauliLabelAdd (p 0) (p 1)) (p 2) = p 3 := by
    apply (frozenBinaryEquiv 3).injective
    rw [frozenBinaryEquiv_add,frozenBinaryEquiv_add]
    have hDouble : ∀ a : ActiveDirection, a + a = 0 := by
      intro a
      funext i
      exact (show ∀ a : ZMod 2 × ZMod 2, a + a = 0 by decide) (a i)
    have h := congrArg (fun w => w + frozenBinaryEquiv 3 (p 3)) hsum
    rwa [add_assoc _ _ (frozenBinaryEquiv 3 (p 3)),hDouble,add_zero,zero_add] at h
  exact not_udp_of_three_active_complete_quartet
    (hComplete _ (hm 0)) (hComplete _ (hm 1)) (hComplete _ (hm 2)) (hComplete _ (hm 3))
    (fun h => (by decide : (0 : Fin 4) ≠ 1) (hp h))
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (hp h))
    (fun h => (by decide : (1 : Fin 4) ≠ 2) (hp h))
    (hComm _ (hm 0) _ (hm 1)) (hComm _ (hm 0) _ (hm 2)) (hComm _ (hm 1) _ (hm 2)) hAdd

/-- In the rank-six physical chart, thirteen omissions and no four-pair
matching imply UDA under UDP, including when the central Z is omitted. -/
theorem aligned_rank_six_thirteen_no_four_pairs {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 6)
    (hcard : (omittedLabels S).card = 13) (hI : (0 : PauliLabel 4) ∈ S)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (hNo : ¬ ∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) : pauliUDA S := by
  classical
  by_cases hcentre : threeActiveCentralLabel 0 1 ∈ S
  · exact no_four_qubit_rank_six_separation_retained_centre_thirteen hUDP hrank hcard.le hform hcentre
  by_contra hbad
  obtain ⟨H,hH,hpos,hR⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  have hT := noncentral_support_card hcard hform hcentre hI
  obtain ⟨A,hA,hAc,hComm⟩ := noncentral_support_has_lagrangian hrank hform hT hNo
  obtain ⟨B,hB⟩ := active_noncentral_basis hrank hform
  let W := directionSpan A
  let J := noncentralSupport S \ A
  let Q := directionSpan J
  obtain ⟨C,hC,hCApply⟩ := leftover_complement B hB A hA hAc hT hComm
  let E : LagrangianBits ≃ₗ[ZMod 2] W :=
    (Module.finBasisOfFinrankEq (ZMod 2) W (dimension_three_of_nine_commuting A hAc hComm)).equivFun.symm
  let g (x : LagrangianLabel) : ActiveFibre := ((E x.1).val,x.2)
  have hg : Function.Injective g := by
    intro a b h
    exact Prod.ext (E.injective (Subtype.ext (congrArg Prod.fst h)))
      (congrArg (fun x : ActiveFibre => x.2) h)
  let mask : Finset LagrangianLabel := univ.filter fun x => g x ∈ A
  have hmask (x : LagrangianLabel) : x ∈ mask ↔ g x ∈ A := by simp [mask]
  have hmaskA : mask.image g = A := by
    ext a
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (hmask x).mp hx
    · intro ha
      let x : W := ⟨a.1,mem_directionSpan ha⟩
      let y : LagrangianLabel := (E.symm x,a.2)
      have he : g y = a := by change ((E (E.symm x)).val,a.2) = a; rw [E.apply_symm_apply]
      exact Finset.mem_image.mpr ⟨y,(hmask _).mpr (he.symm ▸ ha),he⟩
  have hmaskCard : mask.card = 9 := by
    rw [← Finset.card_image_of_injective _ hg,hmaskA,hAc]
  have hmaskZero (x : LagrangianLabel) (hx : x ∈ mask) : x.1 ≠ 0 := by
    have he := (support_mem.mp (hA ((hmask x).mp hx))).1
    intro h
    apply he
    change (E x.1).val = 0
    rw [h,E.map_zero]
    rfl
  let read (v : LagrangianBits) : PauliLabel 3 := (frozenBinaryEquiv 3).symm (E v).val
  have hread (v : LagrangianBits) : frozenBinaryEquiv 3 (read v) = (E v).val :=
    (frozenBinaryEquiv 3).apply_symm_apply _
  have hinj : Function.Injective read := (frozenBinaryEquiv 3).symm.injective.comp
    (Subtype.val_injective.comp E.injective)
  have hRzero (v : LagrangianBits) (h : v ≠ 0) : read v ≠ 0 := by
    intro hz
    have he := congrArg (frozenBinaryEquiv 3) hz
    rw [hread,show frozenBinaryEquiv 3 (0 : PauliLabel 3) = 0 from rfl] at he
    exact h (E.injective (Subtype.ext (he.trans (congrArg Subtype.val E.map_zero).symm)))
  rcases three_pair_lagrangian_frequency_or_quartet mask hmaskCard hmaskZero with hgood | hquartet
  · obtain ⟨z,hz⟩ := hgood
    let TZ := selectedLagrangianLabels mask z
    change TZ.card ≤ 4 ∧ (TZ.card < 4 ∨ (∑ a ∈ TZ, a.1) ≠ 0) at hz
    let L0 := (lagrangianDotLinear z).comp E.symm.toLinearMap
    let L1 := C.constr (ZMod 2) (fun x : J => x.val.2 + 1)
    let L := (L0.coprod L1).comp (W.prodEquivOfIsCompl Q hC).symm.toLinearMap
    have hL (v : LagrangianBits) : L (E v).val = lagrangianDot z v := by
      change (L0.coprod L1) ((W.prodEquivOfIsCompl Q hC).symm (E v).val) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left,LinearMap.coprod_apply,map_zero,add_zero]
      change lagrangianDot z (E.symm (E v)) = _
      rw [E.symm_apply_apply]
    have hLJ (x : J) : L x.val.1 = x.val.2 + 1 := by
      rw [← hCApply x]
      change (L0.coprod L1) ((W.prodEquivOfIsCompl Q hC).symm (C x).val) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right,LinearMap.coprod_apply,map_zero,zero_add]
      exact C.constr_basis _ _ _
    have hTZ (a : LagrangianLabel) : a ∈ TZ ↔ a ∈ mask ∧ lagrangianDot z a.1 = a.2 := by
      simp [TZ,selectedLagrangianLabels]
    let pRead (x : LagrangianLabel) := read x.1
    have hInj : Set.InjOn pRead (TZ : Set LagrangianLabel) := by
      intro a ha b hb he
      have h : a.1 = b.1 := hinj he
      exact Prod.ext h (((hTZ a).mp ha).2.symm.trans (h ▸ ((hTZ b).mp hb).2))
    have hSupport : threeActiveFrequencySupport S L = TZ.image pRead := by
      ext p
      constructor
      · intro hp
        obtain ⟨h0,hpS⟩ : p ≠ 0 ∧ threeActiveCentralLabel p (selectedCentralBit L p) ∉ S :=
          (Finset.mem_filter.mp hp).2
        let x : ActiveFibre := (frozenBinaryEquiv 3 p,L (frozenBinaryEquiv 3 p))
        have hxS : physicalFibre3 x = threeActiveCentralLabel p (selectedCentralBit L p) := by
          change threeActiveCentralLabel ((frozenBinaryEquiv 3).symm (frozenBinaryEquiv 3 p)) _ = _
          rw [Equiv.symm_apply_apply]
          rfl
        have hx0 : x.1 ≠ 0 := fun h => h0 ((frozenBinaryEquiv 3).injective h)
        have hxT : x ∈ noncentralSupport S := support_mem.mpr ⟨hx0,hxS.symm ▸ hpS⟩
        have hxA : x ∈ A := by
          by_contra h
          let y : J := ⟨x,Finset.mem_sdiff.mpr ⟨hxT,h⟩⟩
          have hy := hLJ y
          change x.2 = x.2 + 1 at hy
          exact binary_ne_add_one x.2 hy
        obtain ⟨a,ha,hx⟩ := Finset.mem_image.mp (hmaskA.symm ▸ hxA)
        have hEq := congrArg Prod.fst hx
        have hDot := hL a.1
        change (E a.1).val = x.1 at hEq
        rw [hEq] at hDot
        have h2 : x.2 = a.2 := (congrArg Prod.snd hx).symm
        have hmem : a ∈ TZ := (hTZ a).mpr ⟨ha,hDot.symm.trans h2⟩
        refine Finset.mem_image.mpr ⟨a,hmem,?_⟩
        apply (frozenBinaryEquiv 3).injective
        exact (hread a.1).trans hEq
      · intro hp
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hm,hd⟩ := (hTZ a).mp ha
        have hNot := (support_mem.mp (hA ((hmask a).mp hm))).2
        have hform' : physicalFibre3 (g a) = threeActiveCentralLabel (read a.1)
            (selectedCentralBit L (read a.1)) := by
          change threeActiveCentralLabel (read a.1) (rankSixCentralEquiv.symm a.2) = _
          have hl : L (frozenBinaryEquiv 3 (read a.1)) = a.2 := by rw [hread,hL,hd]
          change _ = threeActiveCentralLabel (read a.1) (rankSixCentralEquiv.symm (L (frozenBinaryEquiv 3 (read a.1))))
          rw [hl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRzero a.1 (hmaskZero _ hm),hform' ▸ hNot⟩
    apply physical_frequency_not_one_positive hH hpos hR hform L
    dsimp only
    rw [hSupport,Finset.card_image_of_injOn hInj]
    refine ⟨hz.1,hz.2.imp id (fun h hZero => h ?_)⟩
    rw [Finset.sum_image (fun a ha b hb h => hInj ha hb h)] at hZero
    have hSum : (E (∑ a ∈ TZ, a.1)).val = 0 := by
      rw [map_sum,Submodule.coe_sum]
      simpa only [pRead,hread] using hZero
    exact E.injective (Subtype.ext (hSum.trans (congrArg Subtype.val E.map_zero).symm))
  · obtain ⟨F,hF,hSum,hAll⟩ := hquartet
    let T := F.image read
    have hCard : T.card = 4 := by rw [show T = F.image read from rfl,Finset.card_image_of_injective _ hinj,hF]
    have hSum' : (∑ p ∈ T, frozenBinaryEquiv 3 p) = 0 := by
      rw [show T = F.image read from rfl,Finset.sum_image (fun a _ b _ h => hinj h)]
      simp_rw [hread]
      rw [← Submodule.coe_sum,← map_sum,hSum,E.map_zero]
      rfl
    have hComplete (p : PauliLabel 3) (hp : p ∈ T) : p ∈ threeActiveComplete S := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hNZ,hMem⟩ := hAll v hv
      rw [threeActiveComplete_mem]
      refine ⟨hRzero v hNZ,fun b => ?_⟩
      have hA' := (hmask (v,rankSixCentralEquiv b)).mp (hMem (rankSixCentralEquiv b))
      have hm := (support_mem.mp (hA hA')).2
      change threeActiveCentralLabel (read v) (rankSixCentralEquiv.symm (rankSixCentralEquiv b)) ∉ S at hm
      rwa [Equiv.symm_apply_apply] at hm
    have hComm' (p : PauliLabel 3) (hp : p ∈ T) (q : PauliLabel 3) (hq : q ∈ T) :
        commutationPairing p q = 0 := by
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hq
      rw [commutationPairing_eq_binary,hread,hread]
      have h := isotropic_directionSpan A hComm (E v).property (E w).val (E w).property
      rw [pauliBilinForm_apply,frozenBinaryPairing_symm] at h
      exact h
    exact not_udp_of_physical_quartet T hCard hSum' hComplete hComm' hUDP

/-- A rank-six separation at thirteen omissions, under the frozen
identity premise, must have four disjoint anticommuting pairs. -/
theorem four_qubit_rank_six_thirteen_has_four_pairs {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hrank : (omittedCommutationMatrix S).rank = 6) (hcard : (omittedLabels S).card = 13)
    (hI : (0 : PauliLabel 4) ∈ S) :
    ∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0 := by
  classical
  by_contra hf
  obtain ⟨U,e,s,hs,hu,hform,hp,_⟩ :=
    four_qubit_thirteen_rank_six_separation_omits_centre hUDP hbad hrank hcard.le
  have hI' : (0 : PauliLabel 4) ∈ e '' S := by
    refine ⟨0,hI,?_⟩
    by_contra he
    have hsId : (1 : RegisterMatrix 4) = s 0 • pauliObservable (e 0) := by
      have he := hu 0
      rw [show pauliObservable (0 : PauliLabel 4) = 1 from pauliObservable_identity,map_one] at he
      exact he
    have hg := congrArg (fun M : RegisterMatrix 4 => M.trace) hsId
    have tr := pauliTraceOrthogonal 4 (0 : PauliLabel 4) (e 0)
    rw [show pauliObservable (0 : PauliLabel 4) = 1 from pauliObservable_identity,Matrix.one_mul,
      ite_eq_right (Ne.symm he)] at tr
    simp only [Matrix.trace_smul,tr,smul_zero,Matrix.trace_one,Fintype.card_pi,Fintype.card_fin] at hg
    norm_num at hg
  have hrank' := (omitted_rank_image_eq e S hp).trans hrank
  have hcard' := (omitted_card_image_eq e S).trans hcard
  have hUDP' := (pauliUDP_signed_unitary_iff U e s hs hu S).mpr hUDP
  have hNo' := no_four_pairs_image e S hp hf
  have hUDA' := aligned_rank_six_thirteen_no_four_pairs hUDP' hrank' hcard' hI' hform hNo'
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

/-- At the thirteen-omission boundary the commutation graph of a
four-qubit separation has matching number exactly four. -/
theorem four_qubit_thirteen_separation_matching_four {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 13)
    (hI : (0 : PauliLabel 4) ∈ S) :
    (∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) ∧
    (¬ ∃ f : Fin 5 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) := by
  obtain ⟨r,h5⟩ := four_qubit_exactly_thirteen_rank_possibilities hUDP hbad hcard
  refine ⟨?_,h5⟩
  rcases r with ⟨_,h4⟩ | h6
  · exact h4
  · exact four_qubit_rank_six_thirteen_has_four_pairs hUDP hbad h6 hcard hI

/-- At the minimum allowed number of omissions, a separating family
cannot omit the identity. Adding it leaves the data comparison unchanged
and would reduce the omission count below the established lower bound. -/
theorem identity_retained_at_thirteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card = 13) :
    (0 : PauliLabel 4) ∈ S := by
  classical
  by_contra hI
  let S' := insert (0 : PauliLabel 4) S
  have hUDP' : pauliUDP S' := by
    intro ρ σ hρ hσ hData
    exact hUDP ρ σ hρ hσ (fun p hp => hData p (Set.mem_insert_of_mem 0 hp))
  have hbad' : ¬pauliUDA S' := by
    intro hUDA'
    apply hbad
    intro ρ σ hρ hσ hData
    apply hUDA' ρ σ hρ hσ
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · rw [show pauliObservable (0 : PauliLabel 4) = 1 from pauliObservable_identity,
        Matrix.one_mul, Matrix.one_mul, hρ.1.2, hσ.2]
    · exact hData p hp
  have hErase : omittedLabels S' = (omittedLabels S).erase 0 := by
    ext q
    simp [S', mem_omittedLabels, not_or]
  have hb := four_qubit_udp_not_uda_support_ge_thirteen hUDP' hbad'
  rw [hErase, Finset.card_erase_of_mem (mem_omittedLabels.mpr hI), hcard] at hb
  omega

theorem four_qubit_matching_number_four_at_thirteen {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) (hcard : (omittedLabels S).card = 13) :
    (∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) ∧
    (¬ ∃ f : Fin 5 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :=
  four_qubit_thirteen_separation_matching_four hUDP hbad hcard
    (identity_retained_at_thirteen hUDP hbad hcard)

end PauliTomography

#print axioms PauliTomography.noncentral_support_has_lagrangian
#print axioms PauliTomography.aligned_rank_six_thirteen_no_four_pairs
#print axioms PauliTomography.four_qubit_rank_six_thirteen_has_four_pairs
#print axioms PauliTomography.four_qubit_thirteen_separation_matching_four
#print axioms PauliTomography.four_qubit_matching_number_four_at_thirteen
