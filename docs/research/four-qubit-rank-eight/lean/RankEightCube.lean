import RankEightSpectralPrimitives
import BinaryWalsh

open Matrix Finset

namespace PauliTomography

abbrev CubeVertex := Fin 4 → ZMod 2

def cubeUnit (i : Fin 4) : CubeVertex := Pi.single i 1

def cubeDot (x y : CubeVertex) : ZMod 2 := ∑ i, x i * y i

def cubeParity (x : CubeVertex) : ZMod 2 := ∑ i, x i

private theorem unit_ne_zero (i : Fin 4) : cubeUnit i ≠ 0 := by
  intro h
  have e := congrFun h i
  simp [cubeUnit] at e

private theorem cubeParity_add_unit (x : CubeVertex) (i : Fin 4) :
    cubeParity (x+cubeUnit i) = cubeParity x + 1 := by
  unfold cubeParity
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  simp [cubeUnit]

private theorem cubeDot_add_unit (w x : CubeVertex) (i : Fin 4) :
    cubeDot w (x+cubeUnit i) = cubeDot w x + w i := by
  unfold cubeDot
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [cubeUnit]
  · intro j _ hj
    simp [cubeUnit,Pi.single_eq_of_ne hj]
  · simp

private theorem cube_ne_add_one (x : ZMod 2) : x ≠ x+1 :=
  (show ∀ x : ZMod 2, x ≠ x+1 by decide) x

private theorem half_card (w : CubeVertex) (hw : w ≠ 0) (b : ZMod 2) :
    ((univ : Finset CubeVertex).filter fun x => cubeDot w x = b).card = 8 := by
  exact (show ∀ w : CubeVertex, w ≠ 0 → ∀ b : ZMod 2,
    ((univ : Finset CubeVertex).filter fun x => cubeDot w x = b).card = 8 by decide) w hw b

private theorem half_sum_zero (d : CubeVertex → ℝ) (w : CubeVertex) (b : ZMod 2)
    (hTotal : ∑ x, d x = 0)
    (hWalsh : (∑ x : CubeVertex, (if cubeDot w x = 0 then 1 else -1 : ℝ) * d x) = 0) :
    (∑ x ∈ univ.filter (fun x => cubeDot w x = b), d x) = 0 := by
  classical
  let Z : Finset CubeVertex := univ.filter fun x => cubeDot w x = 0
  let O : Finset CubeVertex := univ.filter fun x => cubeDot w x = 1
  have hEq : univ \ Z = O := by
    ext x
    simp only [Finset.mem_sdiff,mem_univ,true_and,Z,O,Finset.mem_filter]
    exact (show ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 by decide) (cubeDot w x)
  have hTotal' := Finset.sum_sdiff (f := d) (subset_univ Z)
  rw [hEq,hTotal] at hTotal'
  have hWalsh' : (∑ x ∈ Z, d x) - ∑ x ∈ O, d x = 0 := by
    have hsplit : (∑ x : CubeVertex, (if cubeDot w x = 0 then 1 else -1 : ℝ) * d x) =
        (∑ x ∈ Z, d x) - ∑ x ∈ O, d x := by
      unfold Z O
      simp_rw [ite_mul,one_mul,neg_one_mul]
      rw [Finset.sum_ite,Finset.sum_neg_distrib]
      have h' : (univ.filter (fun x => ¬ cubeDot w x = 0)) =
          univ.filter (fun x => cubeDot w x = 1) := by
        ext x
        simp only [Finset.mem_filter,mem_univ,true_and]
        exact (show ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 by decide) (cubeDot w x)
      rw [h',sub_eq_add_neg]
    rwa [← hsplit]
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · change (∑ x ∈ Z, d x) = 0
    linarith
  · change (∑ x ∈ O, d x) = 0
    linarith

/-- A one-positive Hermitian matrix with four independent nonzero cube
shifts and zero measured Walsh coefficients has two positive diagonal
entries along a single cube axis. Every nonzero measured diagonal
character is odd along that axis. -/
theorem rank_eight_cube_odd_measured
    (H : RegisterMatrix 4) (hH : H.IsHermitian) (hP : positiveCount hH = 1)
    (e : CubeVertex ≃ QubitIndex 4) (W : Finset CubeVertex) (hW : W.Nonempty)
    (hW0 : (0 : CubeVertex) ∉ W)
    (hTrace : H.trace = 0) (hD : ∃ x, (H (e x) (e x)).re ≠ 0)
    (hCube : ∀ x y, x ≠ y → (H (e x) (e y) ≠ 0 ↔ ∃ i : Fin 4, y = x + cubeUnit i))
    (hWalsh : ∀ w ∈ W, (∑ x : CubeVertex,
      (if cubeDot w x = 0 then 1 else -1 : ℝ) * (H (e x) (e x)).re) = 0) :
    ∃ x : CubeVertex, ∃ i : Fin 4, 0 < (H (e x) (e x)).re ∧
      0 < (H (e (x+cubeUnit i)) (e (x+cubeUnit i))).re ∧ ∀ w ∈ W, w i = 1 := by
  classical
  let d (x : CubeVertex) := (H (e x) (e x)).re
  have hSum : ∑ x, d x = 0 := by
    have h := congrArg Complex.re hTrace
    unfold Matrix.trace at h
    rw [← e.sum_comp,Complex.re_sum,Complex.zero_re] at h
    exact h
  have hEx : ∃ x, 0 < d x := by
    by_contra! hn
    obtain ⟨x,hx⟩ := hD
    have hLt : d x < 0 := lt_of_le_of_ne (hn x) hx
    have hRs : (∑ y ∈ univ.erase x, d y) ≤ 0 := Finset.sum_nonpos (fun y _ => hn y)
    have hpart := Finset.sum_erase_add (f := d) (univ : Finset CubeVertex) (Finset.mem_univ x)
    rw [hSum] at hpart
    linarith
  obtain ⟨x,hx⟩ := hEx
  let P := univ.filter (fun x => 0 < d x)
  have hAdj (x y : CubeVertex) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : ∃ i, y = x + cubeUnit i := by
    have h0 := (Finset.mem_filter.mp hx).2
    have h1 := (Finset.mem_filter.mp hy).2
    exact (hCube x y hne).mp (two_positive_diagonal_have_nonzero_entry hH hP.le (e x) (e y) h0 h1)
  have hInj : Set.InjOn cubeParity (P : Set CubeVertex) := by
    intro y hy z hz he
    by_contra hn
    obtain ⟨i,rfl⟩ := hAdj y z hy hz hn
    exact cube_ne_add_one (cubeParity y) (he.trans (cubeParity_add_unit y i))
  have hPcard : P.card ≤ 2 := by
    have h := Finset.card_le_univ (P.image cubeParity)
    rw [Finset.card_image_of_injOn hInj,show Fintype.card (ZMod 2) = 2 by decide] at h
    exact h
  let close := insert x (univ.image fun i : Fin 4 => x + cubeUnit i)
  have hClose : close.card ≤ 5 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans
      (by simp)) 1)
  have hNZCol (y : CubeVertex) : ∃ z, H (e z) (e y) ≠ 0 := by
    let z := y + cubeUnit 0
    have hn : y ≠ z := fun h => unit_ne_zero 0 (add_left_cancel (by simpa [z] using h : y + 0 = y + cubeUnit 0)).symm
    have hp := (hCube y z hn).mpr ⟨0,rfl⟩
    refine ⟨z,fun h => hp ?_⟩
    have he := congrArg (fun M : RegisterMatrix 4 => M (e z) (e y)) hH.eq
    have hs : star (H (e y) (e z)) = 0 := he.trans h
    exact star_eq_zero.mp hs
  have hNeg (y : CubeVertex) (hy : y ∉ close) : d y < 0 := by
    have hne : x ≠ y := by intro h; exact hy (h ▸ Finset.mem_insert_self _ _)
    have hxy : H (e x) (e y) = 0 := by
      by_contra h
      obtain ⟨i,hi⟩ := (hCube x y hne).mp h
      exact hy (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,mem_univ _,hi.symm⟩))
    have hn : ¬ 0 < d y := fun hp => two_positive_diagonal_have_nonzero_entry hH hP.le (e x) (e y) hx hp hxy
    have hz : d y ≠ 0 := by
      intro he
      have hReal : ((H (e y) (e y)).re : ℂ) = H (e y) (e y) := hH.coe_re_apply_self (e y)
      have he' : H (e y) (e y) = 0 := hReal.symm.trans ((congrArg Complex.ofReal he).trans Complex.ofReal_zero)
      obtain ⟨z,hz⟩ := hNZCol y
      exact hz (zero_column_of_nonadjacent_zero_diagonal hH hP hx he' hxy (e z))
    exact lt_of_le_of_ne (le_of_not_gt hn) hz
  have opposite (w : CubeVertex) (hw : w ∈ W) :
      ∃ y, 0 < d y ∧ cubeDot w y = cubeDot w x + 1 := by
    let b := cubeDot w x + 1
    let T := univ.filter fun y => cubeDot w y = b
    have ht : T.card = 8 := half_card w (fun h => hW0 (h ▸ hw)) b
    have hD : 0 < (T \ close).card := by
      have h := Finset.card_le_card_sdiff_add_card (s := T) (t := close)
      omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hD
    have hyT := (Finset.mem_sdiff.mp hy).1
    have hyNeg := hNeg y (Finset.mem_sdiff.mp hy).2
    have hS : (∑ y ∈ T, d y) = 0 := half_sum_zero d w b hSum (hWalsh w hw)
    by_contra! hNone
    have hLe : (∑ z ∈ T.erase y, d z) ≤ 0 := by
      apply Finset.sum_nonpos
      intro z hz
      by_contra! hp
      exact hNone z hp ((Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2)
    have hPart := Finset.sum_erase_add (f := d) T hyT
    rw [hS] at hPart
    linarith
  obtain ⟨w,hw⟩ := hW
  obtain ⟨y,hy,hEq⟩ := opposite w hw
  have hne : x ≠ y := by
    intro h
    rw [← h] at hEq
    exact cube_ne_add_one _ hEq
  have hXP : x ∈ P := Finset.mem_filter.mpr ⟨mem_univ _,hx⟩
  have hYP : y ∈ P := Finset.mem_filter.mpr ⟨mem_univ _,hy⟩
  obtain ⟨i,hi⟩ := hAdj x y hXP hYP hne
  refine ⟨x,i,hx,hi ▸ hy,?_⟩
  intro w hw
  obtain ⟨z,hz,hoz⟩ := opposite w hw
  have hne' : x ≠ z := by
    intro h
    rw [← h] at hoz
    exact cube_ne_add_one _ hoz
  have hZP : z ∈ P := Finset.mem_filter.mpr ⟨mem_univ _,hz⟩
  have hzy : z = y := by
    by_contra h
    have hf : ({x,y,z} : Finset CubeVertex) ⊆ P := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have h3 := Finset.card_le_card hf
    rw [Finset.card_insert_of_notMem (by simpa using (And.intro hne hne')),
      Finset.card_insert_of_notMem (by simpa using Ne.symm h),Finset.card_singleton] at h3
    omega
  rw [hzy,hi,cubeDot_add_unit] at hoz
  exact add_left_cancel hoz

end PauliTomography

#print axioms PauliTomography.rank_eight_cube_odd_measured
