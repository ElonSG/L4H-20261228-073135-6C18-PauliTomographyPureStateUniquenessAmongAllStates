import SingleActiveBlocks
import SpectralSquareRigidity

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

theorem singleActive_positiveCount (B : CentralThree → RegisterMatrix 1)
    (hB : ∀ χ, (B χ).IsHermitian) (hH : (singleActiveAssemble B).IsHermitian) :
    positiveCount hH = ∑ χ, positiveCount (hB χ) := by
  classical
  let H := singleActiveAssemble B
  let v (i : QubitIndex 1 × CentralThree) : ℝ := (hB i.2).eigenvalues i.1
  let D := Matrix.diagonal (fun i => (v i : ℂ))
  have hp : H.charpoly = D.charpoly := by
    change (Matrix.reindex singleActiveIndexEquiv singleActiveIndexEquiv (Matrix.blockDiagonal B)).charpoly = _
    rw [Matrix.charpoly_reindex]
    exact charpoly_eq_of_block_diagonal B hB
  have hDroots : D.charpoly.roots =
      Multiset.map (fun i : QubitIndex 1 × CentralThree => (v i : ℂ)) Finset.univ.val := by
    unfold D
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots := hH.roots_charpoly_eq_eigenvalues
  change H.charpoly.roots = _ at hroots
  rw [hp,hDroots] at hroots
  let sign (c : ℂ) : Prop := 0 < c.re
  let (c : ℂ) : Decidable (sign c) := inferInstanceAs (Decidable (0 < c.re))
  have hcount := congrArg (fun m : Multiset ℂ => (m.filter sign).card) hroots
  rw [Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map] at hcount
  have hs :
      ((Finset.univ : Finset (QubitIndex 1 × CentralThree)).val.filter (fun i => 0 < v i)).card =
        ∑ χ, positiveCount (hB χ) := by
    let e : {i : QubitIndex 1 × CentralThree // 0 < v i} ≃
        (Σ χ : CentralThree, {i : QubitIndex 1 // 0 < (hB χ).eigenvalues i}) := {
      toFun i := ⟨i.val.2, ⟨i.val.1,i.property⟩⟩
      invFun i := ⟨(i.2.val,i.1),i.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    change (Finset.univ.filter (fun i => 0 < v i)).card = _
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).trans Fintype.card_sigma
  calc
    _ = (Finset.univ.filter (fun i => 0 < hH.eigenvalues i)).card := Fintype.card_subtype _
    _ = ((Finset.univ : Finset (QubitIndex 1 × CentralThree)).val.filter (fun i => 0 < v i)).card := by
      change (Multiset.filter (fun i => 0 < hH.eigenvalues i) Finset.univ.val).card = _
      convert hcount.symm using 2
      all_goals rfl
    _ = _ := hs

theorem neg_psd_of_single_active_no_positive {P : RegisterMatrix 1}
    (hP : P.IsHermitian) (hpos : positiveCount hP = 0) :
    (-P).PosSemidef := by
  have hnonpos (i : QubitIndex 1) : hP.eigenvalues i ≤ 0 := by
    by_contra! hp
    have h := Fintype.card_pos_iff.mpr (show Nonempty {i // 0 < hP.eigenvalues i} from ⟨⟨i,hp⟩⟩)
    change 0 < positiveCount hP at h
    omega
  let U := hP.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((-hP.eigenvalues i : ℝ) : ℂ))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i =>
    Complex.zero_le_real.mpr (neg_nonneg.mpr (hnonpos i))
  have hneg : -P = Unitary.conjStarAlgAut ℂ (RegisterMatrix 1) U D := by
    conv_lhs => rw [hP.spectral_theorem]
    rw [← map_neg]
    congr 1
    unfold D
    rw [Matrix.diagonal_neg]
    congr 1
    funext i
    exact (Complex.ofReal_neg _).symm
  rw [hneg, Unitary.conjStarAlgAut_apply, (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff]
  exact hD

end PauliTomography

#print axioms PauliTomography.singleActive_positiveCount
#print axioms PauliTomography.neg_psd_of_single_active_no_positive
