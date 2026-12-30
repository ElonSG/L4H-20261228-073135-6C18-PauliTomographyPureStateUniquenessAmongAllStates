import ThreeActiveQuartetKernel
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole

open Matrix Finset

namespace PauliTomography

private theorem span_commuting_le_orthogonal {n k : ℕ} (v : Fin k → BinaryPauli n)
    (hcomm : ∀ i j, frozenBinaryPairing (v i) (v j) = 0) :
    Submodule.span (ZMod 2) (Set.range v) ≤
      (pauliBilinForm n).orthogonal (Submodule.span (ZMod 2) (Set.range v)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩ w hw
  have hs : Submodule.span (ZMod 2) (Set.range v) ≤ (binaryPairingLinear (v i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hcomm i j
  rw [pauliBilinForm_apply, frozenBinaryPairing_symm]
  exact hs hw

private theorem binary_add_self {n : ℕ} (x : BinaryPauli n) : x + x = 0 := by
  funext i
  exact (show ∀ x : ZMod 2 × ZMod 2, x + x = 0 by decide) (x i)

/-- Five distinct, pairwise commuting complete nonidentity directions
necessarily contain a rank-two kernel witness. -/
theorem not_udp_of_five_commuting_complete {S : Set (PauliLabel 4)}
    (hfive : 5 ≤ (threeActiveComplete S).card)
    (hcomm : ∀ p ∈ threeActiveComplete S, ∀ q ∈ threeActiveComplete S,
       commutationPairing p q = 0) : ¬ pauliUDP S := by
  classical
  let C := threeActiveComplete S
  let e : Fin 5 ↪ C := (Fin.castLEEmb hfive).trans (Fintype.equivFinOfCardEq
    (Fintype.card_coe C)).symm.toEmbedding
  let q (i : Fin 5) := (e i).val
  let v (i : Fin 5) := frozenBinaryEquiv 3 (q i)
  have hv : Function.Injective v :=
    (frozenBinaryEquiv 3).injective.comp (Subtype.val_injective.comp e.injective)
  have hq (i : Fin 5) : q i ∈ C := (e i).property
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hmem (i : Fin 5) : v i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have hIso : W ≤ (pauliBilinForm 3).orthogonal W := by
    apply span_commuting_le_orthogonal
    intro i j
    rw [← commutationPairing_eq_binary]
    exact hcomm _ (hq i) _ (hq j)
  have hle := Submodule.finrank_mono hIso
  rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 3),binary_finrank] at hle
  have hdim : Module.finrank (ZMod 2) W ≤ 3 := by omega
  have hcard : Fintype.card W ≤ 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),show Fintype.card (ZMod 2) = 2 by decide]
    exact Nat.pow_le_pow_right (by decide) hdim
  let P := {xy : Fin 5 × Fin 5 // xy.1 < xy.2}
  let f (xy : P) : W := ⟨v xy.val.1 + v xy.val.2, W.add_mem (hmem _) (hmem _)⟩
  have hP : Fintype.card P = 10 := by decide
  obtain ⟨⟨⟨i,j⟩,hij⟩,⟨⟨k,l⟩,hkl⟩,hne,he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by omega)
  change i < j at hij
  change k < l at hkl
  have hs : v i + v j = v k + v l := congrArg Subtype.val he
  have hik : i ≠ k := by
    intro he
    subst k
    have hjl := hv (add_left_cancel hs)
    apply hne
    exact Subtype.ext (Prod.ext rfl hjl)
  have hil : i ≠ l := by
    intro he
    subst l
    rw [add_comm (v k)] at hs
    have hjk := hv (add_left_cancel hs)
    omega
  have hjk : j ≠ k := by
    intro he
    subst k
    rw [add_comm (v i)] at hs
    have hil := hv (add_left_cancel hs)
    omega
  have hsum : pauliLabelAdd (pauliLabelAdd (q i) (q j)) (q k) = q l := by
    apply (frozenBinaryEquiv 3).injective
    rw [frozenBinaryEquiv_add,frozenBinaryEquiv_add]
    change (v i + v j) + v k = v l
    rw [hs,add_comm (v k) (v l),add_assoc,binary_add_self,add_zero]
  have hnq {a b : Fin 5} (h : a ≠ b) : q a ≠ q b := fun he => h (hv (congrArg (frozenBinaryEquiv 3) he))
  exact not_udp_of_three_active_complete_quartet (hq i) (hq j) (hq k) (hq l)
    (hnq (ne_of_lt hij)) (hnq hik) (hnq hjk)
    (hcomm _ (hq i) _ (hq j)) (hcomm _ (hq i) _ (hq k)) (hcomm _ (hq j) _ (hq k)) hsum

end PauliTomography

#print axioms PauliTomography.not_udp_of_five_commuting_complete
