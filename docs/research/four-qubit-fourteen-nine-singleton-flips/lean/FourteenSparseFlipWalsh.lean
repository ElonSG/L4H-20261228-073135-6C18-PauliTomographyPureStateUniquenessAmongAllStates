import SparseFlipWalsh
import FourteenFrozenBoundary
import RankEightPauliEntries

open Finset Matrix

namespace PauliTomography
namespace SparsePauli

/-- The off-diagonal flip labels are binary displacements of the register. -/
noncomputable def omittedFlips (S : Set (PauliLabel 4)) : Finset CubeVertex :=
  ((omittedLabels S).image pauliFlip).erase 0

private theorem kernel_entry_eq_of_unique_flip {S : Set (PauliLabel 4)}
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) {q : PauliLabel 4}
    (hq : q ∈ omittedLabels S)
    (hUnique : ∀ p ∈ omittedLabels S, pauliFlip p = pauliFlip q → p = q)
    (x y : CubeVertex) (hxy : y = x + pauliFlip q) :
    let e := (binaryRegisterEquiv 4).symm
    H (e x) (e y) = ((observableCoordinate H q).re : ℂ) *
      pauliObservable q (e x) (e y) := by
  classical
  let e := (binaryRegisterEquiv 4).symm
  change H (e x) (e y) = _
  conv_lhs => rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
  rw [sum_eq_single_of_mem q hq]
  · rfl
  · intro p hp hpq
    have hZero : pauliObservable p (e x) (e y) = 0 := by
      by_contra h
      have he := (pauliObservable_entry_ne_zero_iff _ _ _).mp h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy] at he
      exact hpq (hUnique p hp (add_left_cancel he).symm)
    rw [Matrix.smul_apply, hZero, smul_zero]

/-- At fourteen omissions, sparse triangle-free Pauli flips force a common odd
displacement. This uses the actual Pauli matrix, allowing some repeated flips. -/
theorem fourteen_separation_sparse_triangle_free_common_odd {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hBad : ¬ pauliUDA S) (hCard : (omittedLabels S).card = 14)
    (hFlipCard : (omittedFlips S).card ≤ 6)
    (hTriangle : ∀ u ∈ omittedFlips S, ∀ v ∈ omittedFlips S, u ≠ v → u+v ∉ omittedFlips S)
    (hDiagOmitted : ∃ q ∈ omittedLabels S, pauliFlip q = 0)
    (hDiagMeasured : ∃ w : CubeVertex, w ≠ 0 ∧ diagonalPauli w ∈ S)
    (hUnique : ∃ q ∈ omittedLabels S, ∀ p ∈ omittedLabels S, pauliFlip p = pauliFlip q → p = q) :
    ∃ v ∈ omittedFlips S, ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ S → cubeDot w v = 1 := by
  classical
  obtain ⟨H, hH, hPos, _⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hBad
  let e := (binaryRegisterEquiv 4).symm
  have hDiag : ∃ x : CubeVertex, (H (e x) (e x)).re ≠ 0 := by
    by_contra! he
    obtain ⟨q, hq, hz⟩ := hDiagOmitted
    have hHnz := all_fourteen_kernel_coordinates_nonzero hUDP hCard hH hPos q hq
    have hH0 (i : QubitIndex 4) : H i i = 0 := by
      obtain ⟨x, rfl⟩ := e.surjective i
      have h := hH.1.coe_re_apply_self (e x)
      change ((H (e x) (e x)).re : ℂ) = H (e x) (e x) at h
      rw [he x, Complex.ofReal_zero] at h
      exact h.symm
    apply hHnz
    unfold observableCoordinate
    rw [← diagonalPauli_of_flip_zero q hz, diagonalPauli_trace_mul]
    simp [hH0]
  have hSupport (x y : CubeVertex) (hne : x ≠ y) (hNZ : H (e x) (e y) ≠ 0) :
      ∃ v ∈ omittedFlips S, y = x + v := by
    by_contra! hNone
    apply hNZ
    rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    have hZero : pauliObservable p (e x) (e y) = 0 := by
      by_contra h
      have he := (pauliObservable_entry_ne_zero_iff _ _ _).mp h
      change y = x + pauliFlip p at he
      have hf : pauliFlip p ≠ 0 := by
        intro hz
        rw [hz, add_zero] at he
        exact hne he.symm
      exact hNone (pauliFlip p) (mem_erase.mpr ⟨hf, mem_image_of_mem _ hp⟩) he
    rw [Matrix.smul_apply, hZero, smul_zero]
  have hColumn (y : CubeVertex) : ∃ z, H (e z) (e y) ≠ 0 := by
    obtain ⟨q, hq, hqUnique⟩ := hUnique
    let z := y + pauliFlip q
    have hyz : y = z + pauliFlip q := by
      funext i
      exact (show ∀ a b : ZMod 2, a = a+b+b by decide) (y i) (pauliFlip q i)
    have hEntry := kernel_entry_eq_of_unique_flip hH hq hqUnique z y hyz
    change H (e z) (e y) = _ at hEntry
    refine ⟨z, ?_⟩
    rw [hEntry, observableCoordinate_ofReal hH.1]
    exact mul_ne_zero (all_fourteen_kernel_coordinates_nonzero hUDP hCard hH hPos _ hq)
      ((pauliObservable_entry_ne_zero_iff _ _ _).mpr hyz)
  let W := (univ : Finset CubeVertex).filter fun w => w ≠ 0 ∧ diagonalPauli w ∈ S
  have hW : W.Nonempty := by
    obtain ⟨w, hw⟩ := hDiagMeasured
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
  have hW0 : (0 : CubeVertex) ∉ W := fun h => (mem_filter.mp h).2.1 rfl
  have hWalsh (w : CubeVertex) (hw : w ∈ W) : (∑ x : CubeVertex,
      (if cubeDot w x = 0 then 1 else -1 : ℝ) * (H (e x) (e x)).re) = 0 := by
    have h := hH.2.2 (diagonalPauli w) (mem_filter.mp hw).2.2
    rw [diagonalPauli_trace_mul, ← e.sum_comp] at h
    have hr := congrArg Complex.re h
    rw [Complex.re_sum, Complex.zero_re] at hr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
    simpa only [show ∀ x : CubeVertex, binaryWalsh w (binaryRegisterEquiv 4 (e x)) =
        (if cubeDot w x = 0 then 1 else -1 : ℝ) by
      intro x
      rw [show binaryRegisterEquiv 4 (e x) = x from Equiv.apply_symm_apply _ x,
        binaryWalsh_eq_dot]
      rfl] using hr
  obtain ⟨v, hv, hOdd⟩ := sparse_triangle_free_flips_common_odd H hH.1 hPos e hH.2.1 hDiag
    (omittedFlips S) hFlipCard hSupport hColumn hTriangle W hW hW0 hWalsh
  exact ⟨v, hv, fun w hw hm => hOdd w (mem_filter.mpr ⟨mem_univ _, hw, hm⟩)⟩


/-- With nine omitted diagonal labels, full commutation rank guarantees a
uniquely represented flip. There are five remaining labels and at least
four distinct nonzero flips. -/
theorem fourteen_rank_eight_nine_diagonals_common_odd {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hBad : ¬ pauliUDA S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    (hDiagonal : ((omittedLabels S).filter (fun p => pauliFlip p = 0)).card = 9)
    (hTriangle : ∀ u ∈ omittedFlips S, ∀ v ∈ omittedFlips S, u ≠ v → u+v ∉ omittedFlips S) :
    ∃ v ∈ omittedFlips S, ∀ w : CubeVertex, w ≠ 0 → diagonalPauli w ∈ S → cubeDot w v = 1 := by
  classical
  let D := (omittedLabels S).filter (fun p => pauliFlip p = 0)
  let A := (omittedLabels S).filter (fun p => pauliFlip p ≠ 0)
  let F := omittedFlips S
  have hD : D.card = 9 := hDiagonal
  have hA : A.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := omittedLabels S)
      (p := fun p => pauliFlip p = 0)
    change D.card + A.card = (omittedLabels S).card at h
    omega
  have hAF : A.image pauliFlip = F := by
    ext v
    simp only [F, A, omittedFlips, mem_image, mem_filter, mem_erase]
    constructor
    · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
      exact ⟨hn, p, hp, rfl⟩
    · rintro ⟨hn, p, hp, rfl⟩
      exact ⟨p, ⟨hp, hn⟩, rfl⟩
  have hMax : F.card ≤ 5 := by rw [← hAF, ← hA]; exact Finset.card_image_le
  let L := binaryFlipLinear 4 4 (Function.Embedding.refl _)
  have hMap : (omittedBinarySpan S).map L = ⊤ := by
    rw [rank_eight_omitted_span_top hRank, Submodule.map_top,
      LinearMap.range_eq_top.mpr (binaryFlipLinear_surjective _ _ _)]
  have hSpan : Submodule.span (ZMod 2) (F : Set CubeVertex) = ⊤ := by
    apply top_unique
    rw [← hMap, omittedBinarySpan, Submodule.map_span, ← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro v ⟨p, rfl⟩
    change pauliFlip p.val ∈ _
    by_cases hp : pauliFlip p.val = 0
    · rw [hp]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (mem_erase.mpr ⟨hp, mem_image_of_mem _ p.property⟩)
  have hMin : 4 ≤ F.card := by
    have h := finrank_span_finset_le_card (R := ZMod 2) F
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (F : Set CubeVertex)) ≤ F.card at h
    rwa [hSpan, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  have hSingle : ∃ v ∈ F, (A.filter fun p => pauliFlip p = v).card = 1 := by
    by_contra! hNone
    have hFiber (v : CubeVertex) (hv : v ∈ F) : 2 ≤ (A.filter fun p => pauliFlip p = v).card := by
      have hp : 0 < (A.filter fun p => pauliFlip p = v).card := by
        obtain ⟨p, hp, he⟩ := mem_image.mp (hAF.symm ▸ hv)
        exact Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
      have hn := hNone v hv
      omega
    have hBound := Finset.sum_le_sum (s := F) hFiber
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hBound
    rw [← hAF, ← Finset.card_eq_sum_card_image, hA] at hBound
    rw [hAF] at hBound
    omega
  obtain ⟨v, _, hv⟩ := hSingle
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hv
  have hqA : q ∈ A ∧ pauliFlip q = v := by
    exact mem_filter.mp (hq.symm ▸ mem_singleton_self q)
  have hqO := (mem_filter.mp hqA.1).1
  have hUnique (p : PauliLabel 4) (hp : p ∈ omittedLabels S)
      (he : pauliFlip p = pauliFlip q) : p = q := by
    have hpA : p ∈ A := mem_filter.mpr ⟨hp, he ▸ (mem_filter.mp hqA.1).2⟩
    have hpF : p ∈ A.filter (fun p => pauliFlip p = v) :=
      mem_filter.mpr ⟨hpA, he.trans hqA.2⟩
    rwa [hq, mem_singleton] at hpF
  have hDiagOmitted : ∃ p ∈ omittedLabels S, pauliFlip p = 0 := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hDiagMeasured : ∃ w : CubeVertex, w ≠ 0 ∧ diagonalPauli w ∈ S := by
    by_contra! hNone
    let W := (univ : Finset CubeVertex).erase 0
    have hW : W.card = 15 := by decide
    have hSub : W.image diagonalPauli ⊆ D := by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_omittedLabels.mpr (hNone w (mem_erase.mp hw).1), diagonalPauli_flip w⟩
    have hLE := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ (diagonalPauli_injective (n := 4)), hW] at hLE
    omega
  exact fourteen_separation_sparse_triangle_free_common_odd hUDP hBad hCard (hMax.trans (by decide))
    hTriangle hDiagOmitted hDiagMeasured ⟨q, hqO, hUnique⟩

end SparsePauli
end PauliTomography

#print axioms PauliTomography.SparsePauli.fourteen_separation_sparse_triangle_free_common_odd
#print axioms PauliTomography.SparsePauli.fourteen_rank_eight_nine_diagonals_common_odd
