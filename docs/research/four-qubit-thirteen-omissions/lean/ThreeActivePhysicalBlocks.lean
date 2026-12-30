import RankSixPhysicalAlignment
import BlockDiagonalInertia

open Matrix Finset

namespace PauliTomography

def threeActiveRegisterIndex : QubitIndex 3 × Fin 2 ≃ QubitIndex 4 where
  toFun v := Fin.append v.1 (fun _ : Fin 1 => v.2)
  invFun i := (fun j => i (Fin.castAdd 1 j), i 3)
  left_inv v := by
    apply Prod.ext
    · funext i
      change Fin.append v.1 (fun _ : Fin 1 => v.2) (Fin.castAdd 1 i) = _
      exact Fin.append_left _ _ _
    · change Fin.append v.1 (fun _ : Fin 1 => v.2) (Fin.natAdd 3 0) = _
      exact Fin.append_right _ _ _
  right_inv i := by
    funext j
    refine Fin.addCases (m := 3) (n := 1) ?_ ?_ j
    · intro k
      exact Fin.append_left _ _ _
    · intro k
      fin_cases k
      exact Fin.append_right _ _ _

noncomputable def threeCentralSign (χ : Fin 2) : ℝ := if χ = 0 then 1 else -1

noncomputable def threeActiveAssembly (B : Fin 2 → RegisterMatrix 3) : RegisterMatrix 4 :=
  (Matrix.blockDiagonal B).submatrix threeActiveRegisterIndex.symm threeActiveRegisterIndex.symm

noncomputable def threeActiveCoefficient (b : PauliLabel 3 → Fin 2 → ℝ)
    (χ : Fin 2) (p : PauliLabel 3) : ℝ := b p 0 + threeCentralSign χ * b p 1

noncomputable def threeActiveBlock (b : PauliLabel 3 → Fin 2 → ℝ) (χ : Fin 2) : RegisterMatrix 3 :=
  ∑ p, ((threeActiveCoefficient b χ p : ℝ) : ℂ) • pauliObservable p

theorem threeActiveBlock_hermitian (b : PauliLabel 3 → Fin 2 → ℝ) (χ : Fin 2) :
    (threeActiveBlock b χ).IsHermitian := by
  change (threeActiveBlock b χ)ᴴ = threeActiveBlock b χ
  simp [threeActiveBlock,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    fun p : PauliLabel 3 => (observable_isHermitian p).eq]

theorem three_observable_entries (p : PauliLabel 3) (b l r : Fin 2) (i j : QubitIndex 3) :
    (pauliObservable (threeActiveCentralLabel p b)) (threeActiveRegisterIndex (i,l))
        (threeActiveRegisterIndex (j,r)) =
      if l = r then ((if b = 0 then 1 else (threeCentralSign l : ℂ))) * pauliObservable p i j else 0 := by
  change (∏ a : Fin (3+1), singlePauli (threeActiveCentralLabel p b a)
    (Fin.append i (fun _ : Fin 1 => l) a) (Fin.append j (fun _ : Fin 1 => r) a)) = _
  rw [Fin.prod_univ_add]
  simp only [threeActiveCentralLabel, Fin.append_left, Fin.append_right, Fin.prod_univ_one]
  change pauliObservable p i j * singlePauli (if b = 0 then 0 else 3) l r = _
  by_cases h : b = 0
  · rcases eq_or_ne l r with he | he <;> simp [h,he,singlePauli]
  · rcases eq_or_ne l r with he | he
    · by_cases h0 : r = 0 <;> simp [h,he,h0,threeCentralSign,singlePauli]
    · simp [h,he,singlePauli]

private theorem three_active_expansion_eq_assembly (b : PauliLabel 3 → Fin 2 → ℝ) :
    (∑ p, ∑ z, (b p z : ℂ) • pauliObservable (threeActiveCentralLabel p z)) =
      threeActiveAssembly (threeActiveBlock b) := by
  classical
  ext i j
  obtain ⟨⟨i,χ⟩,rfl⟩ := threeActiveRegisterIndex.surjective i
  obtain ⟨⟨j,ψ⟩,rfl⟩ := threeActiveRegisterIndex.surjective j
  simp only [threeActiveAssembly,Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.blockDiagonal_apply',
    Matrix.sum_apply,Matrix.smul_apply,three_observable_entries,smul_eq_mul]
  by_cases h : χ = ψ
  · subst ψ
    simp only [ite_true,threeActiveBlock,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Fin.sum_univ_two,threeActiveCoefficient,Complex.ofReal_add,Complex.ofReal_mul]
    norm_num
    ring
  · simp [h]

theorem three_active_kernel_eq_assembly {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q) :
    ∃ b : PauliLabel 3 → Fin 2 → ℝ, H = threeActiveAssembly (threeActiveBlock b) ∧
      ∀ p z, threeActiveCentralLabel p z ∈ S → b p z = 0 := by
  classical
  let f (c : PauliLabel 3 × Fin 2) := threeActiveCentralLabel c.1 c.2
  let b (p : PauliLabel 3) (z : Fin 2) := (observableCoordinate H (threeActiveCentralLabel p z)).re
  have hb (p : PauliLabel 3) (z : Fin 2) (hq : f (p,z) ∈ S) : b p z = 0 := by
    unfold b observableCoordinate
    rw [hH.2.2 _ hq,zero_div,Complex.zero_re]
  refine ⟨b,?_,hb⟩
  rw [measurementKernel_eq_sum_omitted hH,← three_active_expansion_eq_assembly]
  let W : Finset (PauliLabel 3 × Fin 2) := univ.filter (fun c => f c ∉ S)
  have himage : W.image f = omittedLabels S := by
    ext q
    simp only [W,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,mem_omittedLabels]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact hc
    · intro hq
      obtain ⟨p,z,rfl⟩ := hform q hq
      exact ⟨(p,z),hq,rfl⟩
  rw [← himage,Finset.sum_image (fun _ _ _ _ h => threeActiveCentralLabel_injective h)]
  let g (c : PauliLabel 3 × Fin 2) := (b c.1 c.2 : ℂ) • pauliObservable (f c)
  change (∑ c ∈ W, g c) = _
  rw [show W = univ.filter (fun c => f c ∉ S) from rfl,Finset.sum_filter]
  have hg : (∑ c : PauliLabel 3 × Fin 2, if f c ∉ S then g c else 0) = ∑ c, g c := by
    apply Finset.sum_congr rfl
    rintro ⟨p,z⟩ _
    by_cases h : f (p,z) ∈ S
    · simp [g,h,hb p z h]
    · simp [h]
  rw [hg,Fintype.sum_prod_type]

theorem threeActiveBlock_coefficient (b : PauliLabel 3 → Fin 2 → ℝ) (χ : Fin 2) (p : PauliLabel 3) :
    (observableCoordinate (threeActiveBlock b χ) p).re = threeActiveCoefficient b χ p := by
  classical
  have horth : ∀ q, (pauliObservable p * pauliObservable q).trace =
      if p = q then (2 : ℂ)^3 else 0 := pauliTraceOrthogonal 3 p
  unfold observableCoordinate threeActiveBlock
  simp only [Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,horth]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [mul_div_cancel_right₀ _ (show (2 : ℂ)^3 ≠ 0 by norm_num),Complex.ofReal_re]

theorem threeActiveBlock_restrict_support (b : PauliLabel 3 → Fin 2 → ℝ) (χ : Fin 2)
    (s : Finset (PauliLabel 3)) (hs : ∀ p ∉ s, threeActiveCoefficient b χ p = 0) :
    threeActiveBlock b χ = ∑ p ∈ s, (threeActiveCoefficient b χ p : ℂ) • pauliObservable p := by
  classical
  unfold threeActiveBlock
  exact (Finset.sum_subset (Finset.subset_univ s) (fun p _ h => by simp [hs p h])).symm

end PauliTomography

#print axioms PauliTomography.three_active_kernel_eq_assembly
#print axioms PauliTomography.threeActiveBlock_coefficient
