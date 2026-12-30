import PhysicalWalshBlocks

open Matrix Unitary Polynomial
open scoped ComplexOrder

namespace PauliTomography

theorem charpoly_eq_of_block_diagonal
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : κ → Matrix ι ι ℂ) (hB : ∀ k, (B k).IsHermitian) :
    (Matrix.blockDiagonal B).charpoly =
      (Matrix.diagonal fun i : ι × κ => ((hB i.2).eigenvalues i.1 : ℂ)).charpoly := by
  let U (k : κ) : Matrix ι ι ℂ := (hB k).eigenvectorUnitary
  let V := Matrix.blockDiagonal U
  let D := Matrix.diagonal fun i : ι × κ => ((hB i.2).eigenvalues i.1 : ℂ)
  have hBdiag (k : κ) : B k =
      U k * (Matrix.diagonal fun i => ((hB k).eigenvalues i : ℂ)) * (U k)ᴴ := by
    conv_lhs => rw [(hB k).spectral_theorem]
    rfl
  have hBD : Matrix.blockDiagonal B = V * D * Vᴴ := by
    have hD : D = Matrix.blockDiagonal (fun k => diagonal fun i => ((hB k).eigenvalues i : ℂ)) :=
      (Matrix.blockDiagonal_diagonal (fun k i => ((hB k).eigenvalues i : ℂ))).symm
    unfold V
    rw [hD, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext hBdiag)
  have hVV : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
      show (fun k => (U k)ᴴ * U k) = (1 : κ → Matrix ι ι ℂ) by
        funext k
        exact Unitary.coe_star_mul_self _,
      Matrix.blockDiagonal_one]
  rw [hBD, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]

/-- Positive inertia of a physical block diagonal is the sum of its
active-block positive inertia counts. -/
theorem positiveCount_physical_block_diagonal
    (B : CentralTwo → RegisterMatrix 2)
    (hB : ∀ χ, (B χ).IsHermitian)
    (hH : ((Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).IsHermitian) :
    positiveCount hH = ∑ χ, positiveCount (hB χ) := by
  classical
  let H := (Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm
  let v (i : QubitIndex 2 × CentralTwo) : ℝ := (hB i.2).eigenvalues i.1
  let D := Matrix.diagonal (fun i => (v i : ℂ))
  have hp : H.charpoly = D.charpoly := by
    change (Matrix.reindex blockIndexEquiv blockIndexEquiv (Matrix.blockDiagonal B)).charpoly = _
    rw [Matrix.charpoly_reindex]
    exact charpoly_eq_of_block_diagonal B hB
  have hDroots : D.charpoly.roots =
      Multiset.map (fun i : QubitIndex 2 × CentralTwo => (v i : ℂ)) Finset.univ.val := by
    unfold D
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots := hH.roots_charpoly_eq_eigenvalues
  change H.charpoly.roots = _ at hroots
  rw [hp, hDroots] at hroots
  let sign (c : ℂ) : Prop := 0 < c.re
  let (c : ℂ) : Decidable (sign c) := inferInstanceAs (Decidable (0 < c.re))
  have hcount := congrArg (fun m : Multiset ℂ => (m.filter sign).card) hroots
  rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map] at hcount
  simp only [sign, Function.comp_apply, Complex.ofReal_re] at hcount
  have hs :
      ((Finset.univ : Finset (QubitIndex 2 × CentralTwo)).val.filter (fun i => 0 < v i)).card =
        ∑ χ, positiveCount (hB χ) := by
    let e : {i : QubitIndex 2 × CentralTwo // 0 < v i} ≃
        (Σ χ : CentralTwo, {i : QubitIndex 2 // 0 < (hB χ).eigenvalues i}) := {
      toFun i := ⟨i.val.2, ⟨i.val.1, i.property⟩⟩
      invFun i := ⟨(i.2.val, i.1), i.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    change (Finset.univ.filter (fun i => 0 < v i)).card = _
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).trans Fintype.card_sigma
  calc
    _ = (Finset.univ.filter (fun i => 0 < hH.eigenvalues i)).card := Fintype.card_subtype _
    _ = ((Finset.univ : Finset (QubitIndex 2 × CentralTwo)).val.filter (fun i => 0 < v i)).card := by
      change (Multiset.filter (fun i => 0 < hH.eigenvalues i) Finset.univ.val).card = _
      convert hcount.symm using 2
    _ = _ := hs

/-- The finite central-normal-form expansion is a physical block diagonal. -/
theorem activeCentralExpansion_eq_blockDiagonal (b : PauliLabel 2 → CentralTwo → ℝ) :
    activeCentralExpansion b =
      (Matrix.blockDiagonal (fun χ => physicalBlock χ (activeCentralExpansion b))).submatrix
        blockIndexEquiv.symm blockIndexEquiv.symm := by
  classical
  have hinv : Function.Surjective blockIndexEquiv := blockIndexEquiv.surjective
  ext a d
  obtain ⟨⟨i,χ⟩, rfl⟩ := hinv a
  obtain ⟨⟨j,ψ⟩, rfl⟩ := hinv d
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply']
  by_cases he : χ = ψ
  · subst ψ
    simp only [ite_true]
    rfl
  · simp only [ite_eq_right he, activeCentralExpansion, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro z _
    rw [show pauliObservable (activeCentralLabel p z) (blockIndexEquiv (i,χ)) (blockIndexEquiv (j,ψ)) = 0
      from observable_cross_block_eq_zero p z he i j, smul_zero]

/-- Nonpositive Hermitian blocks are exactly the negatives of PSD blocks. -/
theorem neg_psd_of_positiveCount_zero {n : ℕ} {P : RegisterMatrix n}
    (hP : P.IsHermitian) (hpos : positiveCount hP = 0) :
    (-P).PosSemidef := by
  have hnonpos (i : QubitIndex n) : hP.eigenvalues i ≤ 0 := by
    by_contra! hp
    have h := Fintype.card_pos_iff.mpr (show Nonempty {i // 0 < hP.eigenvalues i} from ⟨⟨i,hp⟩⟩)
    change 0 < positiveCount hP at h
    omega
  let U := hP.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((-hP.eigenvalues i : ℝ) : ℂ))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i =>
    Complex.zero_le_real.mpr (neg_nonneg.mpr (hnonpos i))
  have hneg : -P = conjStarAlgAut ℂ (RegisterMatrix n) U D := by
    conv_lhs => rw [hP.spectral_theorem]
    rw [← map_neg]
    congr 1
    unfold D
    rw [Matrix.diagonal_neg]
    congr 1
    funext i
    exact (Complex.ofReal_neg _).symm
  rw [hneg, conjStarAlgAut_apply, (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff]
  exact hD

/-- A Hermitian block splits into two PSD matrices with the positive
rank equal to its positive inertia. No trace-zero hypothesis is needed. -/
theorem exists_psd_parts_of_block {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian) :
    ∃ P N : RegisterMatrix n, P.PosSemidef ∧ N.PosSemidef ∧
      P.rank = positiveCount hH ∧ H = P - N := by
  classical
  let C := conjStarAlgAut ℂ (RegisterMatrix n) hH.eigenvectorUnitary
  let p (i : QubitIndex n) := max (hH.eigenvalues i) 0
  let m (i : QubitIndex n) := max (-hH.eigenvalues i) 0
  let P := C (Matrix.diagonal fun i => (p i : ℂ))
  let N := C (Matrix.diagonal fun i => (m i : ℂ))
  have hpsd (s : QubitIndex n → ℝ) (hs : ∀ i, 0 ≤ s i) :
      (C (Matrix.diagonal fun i => (s i : ℂ))).PosSemidef := by
    unfold C
    rw [conjStarAlgAut_apply, (Unitary.isUnit_coe (U := hH.eigenvectorUnitary)).posSemidef_star_right_conjugate_iff]
    exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hs i)
  refine ⟨P,N,hpsd p (fun _ => le_max_right _ _), hpsd m (fun _ => le_max_right _ _), ?_, ?_⟩
  · unfold P C
    rw [conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := star hH.eigenvectorUnitary))),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := hH.eigenvectorUnitary))),
      Matrix.rank_diagonal]
    unfold positiveCount
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    by_cases hi : 0 < hH.eigenvalues i
    · simp [p, hi, max_eq_left hi.le, hi.ne']
    · simp [p, hi, max_eq_right (le_of_not_gt hi)]
  · unfold P N
    rw [← map_sub, Matrix.diagonal_sub]
    conv_lhs => rw [hH.spectral_theorem]
    congr 1
    congr 1
    funext i
    change (hH.eigenvalues i : ℂ) = (p i : ℂ) - m i
    rw [← Complex.ofReal_sub]
    congr 1
    by_cases hi : 0 ≤ hH.eigenvalues i
    · simp [p, m, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
    · simp [p, m, max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]

end PauliTomography

#print axioms PauliTomography.positiveCount_physical_block_diagonal
#print axioms PauliTomography.activeCentralExpansion_eq_blockDiagonal
