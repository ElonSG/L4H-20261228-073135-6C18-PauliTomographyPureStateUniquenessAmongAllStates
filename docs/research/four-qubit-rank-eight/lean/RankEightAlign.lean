import RankEightSupport
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Finset Unitary

namespace PauliTomography

def rankEightZ (i : Fin 4) : BinaryPauli 4 := Pi.single i (0,1)

theorem rankEightZ_pairing (x : BinaryPauli 4) (i : Fin 4) :
    frozenBinaryPairing x (rankEightZ i) = (x i).1 := by
  classical
  unfold frozenBinaryPairing rankEightZ
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · simp

private def rankEightLiftFirst (x : BinaryPauli 1) : BinaryPauli 4 :=
  Fin.append x (0 : BinaryPauli 3)

private def rankEightProjectFirst (x : BinaryPauli 4) : BinaryPauli 1 :=
  fun i => x (Fin.castAdd 3 i)

private theorem rankEight_pairing_first (x : BinaryPauli 4) (y : BinaryPauli 1) :
    frozenBinaryPairing x (rankEightLiftFirst y) = frozenBinaryPairing (rankEightProjectFirst x) y := by
  unfold frozenBinaryPairing
  change (∑ j : Fin (1+3), ((x j).1 * (rankEightLiftFirst y j).2 +
    (x j).2 * (rankEightLiftFirst y j).1)) = _
  rw [Fin.sum_univ_add]
  simp only [rankEightLiftFirst,Fin.append_left,Fin.append_right,rankEightProjectFirst,
    Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,Finset.sum_const_zero]

private theorem rankEight_zero_project_in_span (x : BinaryPauli 4)
    (hZero : rankEightProjectFirst x = 0)
    (hComm : ∀ i : Fin 3, frozenBinaryPairing x (rankEightZ i.succ) = 0) :
    x ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => rankEightZ i.succ) := by
  let z (i : Fin 3) := (x i.succ).2
  have hEq : x = ∑ i : Fin 3, z i • rankEightZ i.succ := by
    funext i
    have hx0 : x 0 = 0 := congrFun hZero 0
    have hx1 (j : Fin 3) : (x j.succ).1 = 0 := (rankEightZ_pairing x j.succ).symm.trans (hComm j)
    have h1 := hx1 0
    have h2 := hx1 1
    have h3 := hx1 2
    change (x 1).1 = 0 at h1
    change (x 2).1 = 0 at h2
    change (x 3).1 = 0 at h3
    fin_cases i <;> simp [z,rankEightZ,Fin.sum_univ_succ,Pi.single_apply,hx0]
    all_goals exact Prod.ext (by assumption) rfl
  rw [hEq]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

private theorem rankEight_fix_extra_axis (x : BinaryPauli 4)
    (hIndependent : x ∉ Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => rankEightZ i.succ))
    (hComm : ∀ i : Fin 3, frozenBinaryPairing x (rankEightZ i.succ) = 0) :
    ∃ t : List (BinaryPauli 4), binaryTransvectionChain t x = rankEightZ 0 ∧
      ∀ i : Fin 3, binaryTransvectionChain t (rankEightZ i.succ) = rankEightZ i.succ := by
  have hX : rankEightProjectFirst x ≠ 0 := fun h => hIndependent (rankEight_zero_project_in_span x h hComm)
  have hZ : rankEightProjectFirst (rankEightZ 0) ≠ 0 := by decide
  obtain ⟨u,hu,hv⟩ := frozenBinaryPairing_common_partner
    (rankEightProjectFirst x) (rankEightProjectFirst (rankEightZ 0)) hX hZ
  let v := rankEightLiftFirst u
  have h₁ : frozenBinaryPairing x v = 1 := (rankEight_pairing_first x u).trans hu
  have h₂ : frozenBinaryPairing v (rankEightZ 0) = 1 := by
    rw [frozenBinaryPairing_symm,rankEight_pairing_first]
    exact hv
  have hV (i : Fin 3) : frozenBinaryPairing v (rankEightZ i.succ) = 0 := by
    rw [rankEightZ_pairing]
    fin_cases i <;> rfl
  have hZ' : ∀ i : Fin 3, frozenBinaryPairing (rankEightZ 0) (rankEightZ i.succ) = 0 := by decide
  refine ⟨[x+v,v+rankEightZ 0],?_,?_⟩
  · change binaryTransvection (v+rankEightZ 0) (binaryTransvection (x+v) x) = _
    rw [binaryTransvection_maps h₁,binaryTransvection_maps h₂]
  · intro i
    have hL : frozenBinaryPairing (x+v) (rankEightZ i.succ) = 0 := by
      rw [frozenBinaryPairing_add_left,hComm,hV,add_zero]
    have hR : frozenBinaryPairing (v+rankEightZ 0) (rankEightZ i.succ) = 0 := by
      rw [frozenBinaryPairing_add_left,hV,hZ',add_zero]
    change binaryTransvection (v+rankEightZ 0) (binaryTransvection (x+v) (rankEightZ i.succ)) = _
    rw [binaryTransvection_fixes hL,binaryTransvection_fixes hR]

private theorem align_three_basis_vectors {k : ℕ} {W : Submodule (ZMod 2) (BinaryPauli 4)}
    (B : Module.Basis (Fin k) (ZMod 2) W) (e : Fin 3 ↪ Fin k)
    (hComm : W ≤ (pauliBilinForm 4).orthogonal W) :
    ∃ t : List (BinaryPauli 4), ∀ i : Fin 3,
      binaryTransvectionChain t (B (e i)).val = rankEightZ i.succ := by
  let a := B (e 1)
  let b := B (e 2)
  let c := B (e 0)
  have hNE {i j : Fin 3} (h : i ≠ j) : (B (e i)).val ≠ (B (e j)).val :=
    fun h' => h (e.injective (B.injective (Subtype.ext h')))
  have hZ (i : Fin 3) : (B (e i)).val ≠ 0 := fun h => B.ne_zero _ (Subtype.ext h)
  have hP (u v : W) : frozenBinaryPairing u.val v.val = 0 := by
    have h := hComm v.property u.val u.property
    rwa [pauliBilinForm_apply] at h
  have hC : c.val ≠ a.val + b.val := by
    intro h
    have h' : c = a + b := Subtype.ext h
    have hh := congrArg (B.coord (e 0)) h'
    have h01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
    have h02 : e 0 ≠ e 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
    simp [a,b,c,B.coord_apply,h01,h02] at hh
  obtain ⟨t,ha,hb,hc⟩ := exists_binary_align_central_triple a.val b.val c.val
    (hZ 1) (hZ 2) (hNE (by decide : (1 : Fin 3) ≠ 2)) (hZ 0)
    (hNE (by decide : (0 : Fin 3) ≠ 1)) (hNE (by decide : (0 : Fin 3) ≠ 2))
    hC (hP a b) (hP a c) (hP b c)
  refine ⟨t,?_⟩
  intro i
  fin_cases i
  · exact hc
  · exact ha
  · exact hb

/-- Align a three-dimensional commuting span to the last three Z axes,
including a preimage in the original span for each axis. -/
theorem align_dimension_three_isotropic_tail_with_axes {W : Submodule (ZMod 2) (BinaryPauli 4)}
    (hDim : Module.finrank (ZMod 2) W = 3) (hComm : W ≤ (pauliBilinForm 4).orthogonal W) :
    ∃ t : List (BinaryPauli 4),
      (∀ x ∈ W, ∀ i : Fin 4, (binaryTransvectionChain t x i).1 = 0) ∧
      (∀ x ∈ W, binaryTransvectionChain t x 0 = 0) ∧
      ∀ i : Fin 3, ∃ x ∈ W, binaryTransvectionChain t x = rankEightZ i.succ := by
  let B := Module.finBasisOfFinrankEq (ZMod 2) W hDim
  obtain ⟨t,ht⟩ := align_three_basis_vectors B (Function.Embedding.refl _) hComm
  obtain ⟨F,hF⟩ := binaryTransvectionChain_linear t
  let L := F.comp W.subtype
  have hh (w : W) : L w = ∑ j, B.repr w j • rankEightZ j.succ := by
    nth_rw 1 [← B.sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [map_smul]
      have he : L (B j) = rankEightZ j.succ := (hF (B j).val).trans (ht j)
      rw [he])
  refine ⟨t,fun x hx i => ?_,fun x hx => ?_,fun i => ⟨(B i).val,(B i).property,ht i⟩⟩
  · rw [← hF]
    change (L ⟨x,hx⟩ i).1 = 0
    rw [hh,Finset.sum_apply,Prod.fst_sum]
    exact Finset.sum_eq_zero (fun j _ => by by_cases h : i = j.succ <;> simp [rankEightZ,h])
  · rw [← hF]
    change L ⟨x,hx⟩ 0 = 0
    rw [hh,Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _ => by simp [rankEightZ])

/-- Three axes of a commuting subspace can be aligned to the last three
physical Z observable directions. -/
theorem align_dimension_three_isotropic_tail {W : Submodule (ZMod 2) (BinaryPauli 4)}
    (hDim : Module.finrank (ZMod 2) W = 3) (hComm : W ≤ (pauliBilinForm 4).orthogonal W) :
    ∃ t : List (BinaryPauli 4),
      (∀ x ∈ W, ∀ i : Fin 4, (binaryTransvectionChain t x i).1 = 0) ∧
      ∀ x ∈ W, binaryTransvectionChain t x 0 = 0 := by
  obtain ⟨t,hflip,hfirst,_⟩ := align_dimension_three_isotropic_tail_with_axes hDim hComm
  exact ⟨t,hflip,hfirst⟩

theorem align_dimension_three_isotropic {W : Submodule (ZMod 2) (BinaryPauli 4)}
    (hDim : Module.finrank (ZMod 2) W = 3) (hComm : W ≤ (pauliBilinForm 4).orthogonal W) :
    ∃ t : List (BinaryPauli 4), ∀ x ∈ W, ∀ i : Fin 4, (binaryTransvectionChain t x i).1 = 0 := by
  obtain ⟨t,ht,_⟩ := align_dimension_three_isotropic_tail hDim hComm
  exact ⟨t,ht⟩

/-- All four axes of a maximal commuting binary subspace can be aligned
to physical Z directions. -/
theorem align_dimension_four_isotropic {W : Submodule (ZMod 2) (BinaryPauli 4)}
    (hDim : Module.finrank (ZMod 2) W = 4) (hComm : W ≤ (pauliBilinForm 4).orthogonal W) :
    ∃ t : List (BinaryPauli 4), ∀ x ∈ W, ∀ i : Fin 4, (binaryTransvectionChain t x i).1 = 0 := by
  classical
  let B := Module.finBasisOfFinrankEq (ZMod 2) W hDim
  let e : Fin 3 ↪ Fin 4 := ⟨Fin.succ,Fin.succ_injective _⟩
  obtain ⟨t,ht⟩ := align_three_basis_vectors B e hComm
  obtain ⟨F,hF⟩ := binaryTransvectionChain_linear t
  let L := F.comp W.subtype
  let x := F (B 0).val
  have hFInj : Function.Injective F := by
    intro p q h
    rw [hF,hF] at h
    exact binaryTransvectionChain_injective t h
  have hFaxes (i : Fin 3) : L (B i.succ) = rankEightZ i.succ := by
    change F (B (e i)).val = _
    rw [hF,ht]
  have hP (i : Fin 3) : frozenBinaryPairing x (rankEightZ i.succ) = 0 := by
    rw [← hFaxes i]
    change frozenBinaryPairing (F (B 0).val) (F (B i.succ).val) = 0
    rw [hF,hF,binaryTransvectionChain_preserves]
    have h := hComm (B i.succ).property (B 0).val (B 0).property
    rwa [pauliBilinForm_apply] at h
  have hNon : x ∉ Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => rankEightZ i.succ) := by
    let V := Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => B i.succ)
    have hMap : V.map L = Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => rankEightZ i.succ) := by
      unfold V
      rw [Submodule.map_span,← Set.range_comp]
      exact congrArg (fun f : Fin 3 → BinaryPauli 4 => Submodule.span (ZMod 2) (Set.range f))
        (funext hFaxes)
    rw [← hMap]
    rintro ⟨y,hy,he⟩
    have hEq : y = B 0 := Subtype.ext (hFInj he)
    have hVan : V ≤ (B.coord 0).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change B.coord 0 (B i.succ) = 0
      rw [B.coord_apply]
      simp
    have hh : B.coord 0 y = 0 := hVan hy
    rw [hEq] at hh
    simp at hh
  obtain ⟨u,hu,hFix⟩ := rankEight_fix_extra_axis x hNon hP
  have hFinal (i : Fin 4) : binaryTransvectionChain (t++u) (B i).val = rankEightZ i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [binaryTransvectionChain_append,← hF]
      exact hu
    · rw [binaryTransvectionChain_append]
      change binaryTransvectionChain u (binaryTransvectionChain t (B (e j)).val) = _
      rw [ht,hFix]
  obtain ⟨J,hJ⟩ := binaryTransvectionChain_linear (t++u)
  refine ⟨t++u,fun a ha i => ?_⟩
  let w : W := ⟨a,ha⟩
  let L' := J.comp W.subtype
  have hh : L' w = ∑ j, B.repr w j • rankEightZ j := by
    nth_rw 1 [← B.sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [map_smul]
      have he : L' (B j) = rankEightZ j := (hJ (B j).val).trans (hFinal j)
      rw [he])
  rw [← hJ]
  change (L' w i).1 = 0
  rw [hh,Finset.sum_apply,Prod.fst_sum]
  exact Finset.sum_eq_zero (fun j _ => by by_cases h : i = j <;> simp [rankEightZ,h])

end PauliTomography

#print axioms PauliTomography.align_dimension_three_isotropic
#print axioms PauliTomography.align_dimension_three_isotropic_tail
#print axioms PauliTomography.align_dimension_four_isotropic
