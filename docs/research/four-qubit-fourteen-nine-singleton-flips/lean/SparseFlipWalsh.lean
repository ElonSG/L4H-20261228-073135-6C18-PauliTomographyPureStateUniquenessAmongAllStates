import RankEightCube

open Finset

namespace PauliTomography

private theorem cubeDot_add (w x y : CubeVertex) :
    cubeDot w (x + y) = cubeDot w x + cubeDot w y := by
  simp [cubeDot, mul_add, Finset.sum_add_distrib]

private theorem cube_add_twice (x y : CubeVertex) : x + (x + y) = y := by
  funext i
  exact (show ∀ a b : ZMod 2, a + (a + b) = b by decide) (x i) (y i)

private theorem cubeDot_half_sum (d : CubeVertex → ℝ) (w : CubeVertex) (b : ZMod 2)
    (hTrace : ∑ x, d x = 0)
    (hWalsh : (∑ x : CubeVertex, (if cubeDot w x = 0 then 1 else -1 : ℝ) * d x) = 0) :
    (∑ x ∈ univ.filter (fun x => cubeDot w x = b), d x) = 0 := by
  classical
  have hb (t : ZMod 2) : (if t = 0 then (1 : ℝ) else -1) =
      (2 * (if t = 0 then (1 : ℝ) else 0)) - 1 := by
    split <;> norm_num
  have hh : (∑ x : CubeVertex, (if cubeDot w x = 0 then 1 else 0 : ℝ) * d x) =
      ∑ x ∈ univ.filter (fun x => cubeDot w x = 0), d x := by
    simp [ite_mul, Finset.sum_ite]
  have he : (∑ x ∈ univ.filter (fun x => cubeDot w x = 0), d x) = 0 := by
    simp_rw [hb, sub_mul, mul_assoc] at hWalsh
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hh] at hWalsh
    simp only [one_mul, hTrace, sub_zero] at hWalsh
    linarith
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) b with rfl | rfl
  · exact he
  · have hCompl : (univ : Finset CubeVertex) \ univ.filter (fun x => cubeDot w x = 0) =
        univ.filter (fun x => cubeDot w x = 1) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_univ, true_and]
      exact (show ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 by decide) _
    have h := Finset.sum_sdiff (f := d) (subset_univ (univ.filter (fun x => cubeDot w x = 0)))
    rw [hCompl, he, add_zero, hTrace] at h
    exact h

/-- For each vanishing nontrivial Walsh character, both half-spaces contain a positive
entry. A degree bound supplies a strictly negative entry in each half-space. -/
theorem sparse_flip_positive_on_both_halves (H : RegisterMatrix 4) (hH : H.IsHermitian)
    (hP : positiveCount hH = 1) (e : CubeVertex ≃ QubitIndex 4)
    (hTrace : H.trace = 0) (hDiag : ∃ x, (H (e x) (e x)).re ≠ 0)
    (F : Finset CubeVertex) (hFcard : F.card ≤ 6)
    (hSupport : ∀ x y, x ≠ y → H (e x) (e y) ≠ 0 → ∃ v ∈ F, y = x + v)
    (hColumn : ∀ y, ∃ z, H (e z) (e y) ≠ 0)
    (w : CubeVertex) (hw : w ≠ 0) (hW : (∑ x : CubeVertex,
      (if cubeDot w x = 0 then 1 else -1 : ℝ) * (H (e x) (e x)).re) = 0) (b : ZMod 2) :
    ∃ y, cubeDot w y = b ∧ 0 < (H (e y) (e y)).re := by
  classical
  let d (x : CubeVertex) := (H (e x) (e x)).re
  have hSum : ∑ x, d x = 0 := by
    have h := congrArg Complex.re hTrace
    unfold Matrix.trace at h
    rwa [← e.sum_comp, Complex.re_sum, Complex.zero_re] at h
  have hPos : ∃ x, 0 < d x := by
    by_contra! hn
    obtain ⟨x, hx⟩ := hDiag
    have hLt : d x < 0 := lt_of_le_of_ne (hn x) hx
    have hNonpos : (∑ y ∈ univ.erase x, d y) ≤ 0 := Finset.sum_nonpos (fun y _ => hn y)
    have hPart := Finset.sum_erase_add (f := d) univ (mem_univ x)
    linarith
  obtain ⟨x, hx⟩ := hPos
  let close := insert x (F.image (fun v => x + v))
  have hClose : close.card ≤ 7 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hFcard) 1)
  let T := univ.filter (fun y => cubeDot w y = b)
  have hT : T.card = 8 :=
    (show ∀ w : CubeVertex, w ≠ 0 → ∀ b : ZMod 2,
       ((univ : Finset CubeVertex).filter fun y => cubeDot w y = b).card = 8 by decide) w hw b
  have hDiff : 0 < (T \ close).card := by
    have h := Finset.card_le_card_sdiff_add_card (s := T) (t := close)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hDiff
  obtain ⟨hyT, hyClose⟩ := Finset.mem_sdiff.mp hy
  have hne : x ≠ y := fun h => hyClose (h ▸ Finset.mem_insert_self _ _)
  have hZero : H (e x) (e y) = 0 := by
    by_contra hz
    obtain ⟨v, hv, rfl⟩ := hSupport x y hne hz
    exact hyClose (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
  have hNonpos : d y ≤ 0 := le_of_not_gt fun h =>
    two_positive_diagonal_have_nonzero_entry hH hP.le (e x) (e y) hx h hZero
  have hyNe : d y ≠ 0 := by
    intro h
    have hyDiag : H (e y) (e y) = 0 := by
      rw [← hH.coe_re_apply_self (e y)]
      change ((d y : ℝ) : ℂ) = 0
      rw [h, Complex.ofReal_zero]
    obtain ⟨z, hz⟩ := hColumn y
    exact hz (zero_column_of_nonadjacent_zero_diagonal hH hP hx hyDiag hZero (e z))
  have hyNeg : d y < 0 := lt_of_le_of_ne hNonpos hyNe
  have hHalf : (∑ z ∈ T, d z) = 0 := cubeDot_half_sum d w b hSum hW
  by_contra! hNone
  have hLe : (∑ z ∈ T.erase y, d z) ≤ 0 := by
    apply Finset.sum_nonpos
    intro z hz
    exact hNone z (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
  have hPart := Finset.sum_erase_add (f := d) T hyT
  linarith

/-- Triangle-free support forces a common odd shift for every retained nontrivial
Walsh character of a one-positive Hermitian matrix. -/
theorem sparse_triangle_free_flips_common_odd (H : RegisterMatrix 4) (hH : H.IsHermitian)
    (hP : positiveCount hH = 1) (e : CubeVertex ≃ QubitIndex 4)
    (hTrace : H.trace = 0) (hDiag : ∃ x, (H (e x) (e x)).re ≠ 0)
    (F : Finset CubeVertex) (hFcard : F.card ≤ 6)
    (hSupport : ∀ x y, x ≠ y → H (e x) (e y) ≠ 0 → ∃ v ∈ F, y = x + v)
    (hColumn : ∀ y, ∃ z, H (e z) (e y) ≠ 0)
    (hTriangle : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u + v ∉ F)
    (W : Finset CubeVertex) (hW : W.Nonempty) (hW0 : (0 : CubeVertex) ∉ W)
    (hWalsh : ∀ w ∈ W, (∑ x : CubeVertex,
      (if cubeDot w x = 0 then 1 else -1 : ℝ) * (H (e x) (e x)).re) = 0) :
    ∃ v ∈ F, ∀ w ∈ W, cubeDot w v = 1 := by
  classical
  let d (x : CubeVertex) := (H (e x) (e x)).re
  have hBoth (w : CubeVertex) (hw : w ∈ W) (b : ZMod 2) : ∃ y, cubeDot w y = b ∧ 0 < d y :=
    sparse_flip_positive_on_both_halves H hH hP e hTrace hDiag F hFcard hSupport hColumn w
      (fun h => hW0 (h ▸ hw)) (hWalsh w hw) b
  obtain ⟨w, hw⟩ := hW
  obtain ⟨x, hx0, hx⟩ := hBoth w hw 0
  obtain ⟨y, hy1, hy⟩ := hBoth w hw 1
  have hxy : x ≠ y := by
    intro he
    rw [he, hy1] at hx0
    exact one_ne_zero hx0
  have hEdge (x y : CubeVertex) (hx : 0 < d x) (hy : 0 < d y) (hne : x ≠ y) : x + y ∈ F := by
    obtain ⟨v, hv, he⟩ := hSupport x y hne
      (two_positive_diagonal_have_nonzero_entry hH hP.le (e x) (e y) hx hy)
    rwa [he, cube_add_twice]
  have hOnly (z : CubeVertex) (hz : 0 < d z) : z = x ∨ z = y := by
    by_contra! h
    have hu := hEdge x y hx hy hxy
    have hv := hEdge x z hx hz h.1.symm
    have huv : x + y ≠ x + z := fun he => h.2 (add_left_cancel he).symm
    apply hTriangle _ hu _ hv huv
    rw [add_comm x y, add_assoc y x (x + z), cube_add_twice]
    exact hEdge y z hy hz h.2.symm
  refine ⟨x + y, hEdge x y hx hy hxy, ?_⟩
  intro u hu
  obtain ⟨a, ha0, ha⟩ := hBoth u hu 0
  obtain ⟨b, hb1, hb⟩ := hBoth u hu 1
  rcases hOnly a ha with rfl | rfl <;> rcases hOnly b hb with rfl | rfl
  · rw [ha0] at hb1
    exact (zero_ne_one hb1).elim
  · rw [cubeDot_add, ha0, hb1, zero_add]
  · rw [cubeDot_add, ha0, hb1, add_zero]
  · rw [ha0] at hb1
    exact (zero_ne_one hb1).elim

end PauliTomography

#print axioms PauliTomography.sparse_triangle_free_flips_common_odd
