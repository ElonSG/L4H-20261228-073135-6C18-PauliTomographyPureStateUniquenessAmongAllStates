import TensorSumInertia
import ThreeActiveFrequencyAggregate

open Matrix Finset
open scoped Kronecker

namespace PauliTomography

private def leftLabel (p : PauliLabel 2) : PauliLabel 3 :=
  Fin.append p (0 : PauliLabel 1)

private def rightLabel (p : PauliLabel 1) : PauliLabel 3 :=
  Fin.append 0 p

private def productIndex : QubitIndex 2 × QubitIndex 1 ≃ QubitIndex 3 :=
  Fin.appendEquiv 2 1

private theorem leftLabel_injective : Function.Injective leftLabel := by
  intro p q h
  funext i
  have he := congrFun h (Fin.castAdd 1 i)
  simpa [leftLabel,Fin.append_left] using he

private theorem rightLabel_injective : Function.Injective rightLabel := by
  intro p q h
  funext i
  have he := congrFun h (Fin.natAdd 2 i)
  simpa [rightLabel,Fin.append_right] using he

private theorem left_right_labels (p : PauliLabel 2) (q : PauliLabel 1)
    (h : leftLabel p = rightLabel q) : p = 0 := by
  funext i
  have he := congrFun h (Fin.castAdd 1 i)
  simpa [leftLabel,rightLabel,Fin.append_left] using he

private theorem product_observable (p : PauliLabel 2) (q : PauliLabel 1) :
    pauliObservable (Fin.append p q) =
      Matrix.reindex productIndex productIndex (pauliObservable p ⊗ₖ pauliObservable q) := by
  ext i j
  obtain ⟨⟨u,v⟩,rfl⟩ := productIndex.surjective i
  obtain ⟨⟨x,y⟩,rfl⟩ := productIndex.surjective j
  rw [Matrix.reindex_apply]
  change (∏ a : Fin (2+1), singlePauli (Fin.append p q a)
    (Fin.append u v a) (Fin.append x y a)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

private theorem left_observable (p : PauliLabel 2) :
    pauliObservable (leftLabel p) =
      Matrix.reindex productIndex productIndex (pauliObservable p ⊗ₖ (1 : RegisterMatrix 1)) := by
  rw [← show pauliObservable (0 : PauliLabel 1) = 1 from pauliObservable_identity]
  exact product_observable p 0

private theorem right_observable (p : PauliLabel 1) :
    pauliObservable (rightLabel p) =
      Matrix.reindex productIndex productIndex ((1 : RegisterMatrix 2) ⊗ₖ pauliObservable p) := by
  rw [← show pauliObservable (0 : PauliLabel 2) = 1 from pauliObservable_identity]
  exact product_observable 0 p

private theorem trace_sum_nonidentity {n : ℕ} (U : Finset (PauliLabel n))
    (hn : (0 : PauliLabel n) ∉ U) (a : PauliLabel n → ℝ) :
    (∑ p ∈ U, (a p : ℂ) • pauliObservable p).trace = 0 := by
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := pauliTraceOrthogonal n (0 : PauliLabel n) p
  have hne : (0 : PauliLabel n) ≠ p := fun he => hn (he.symm ▸ hp)
  rw [show pauliObservable (0 : PauliLabel n) = 1 from pauliObservable_identity,
    Matrix.one_mul,ite_eq_right hne] at h
  simp [Matrix.trace_smul,h]

private theorem sum_hermitian {n : ℕ} (U : Finset (PauliLabel n))
    (a : PauliLabel n → ℝ) :
    (∑ p ∈ U, (a p : ℂ) • pauliObservable p).IsHermitian := by
  change (∑ p ∈ U, (a p : ℂ) • pauliObservable p)ᴴ = _
  simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    fun p : PauliLabel n => (observable_isHermitian p).eq]

private theorem reindex_sum_left (U : Finset (PauliLabel 2)) (a : PauliLabel 3 → ℝ) :
    (∑ p ∈ U, (a (leftLabel p) : ℂ) • pauliObservable (leftLabel p)) =
      Matrix.reindex productIndex productIndex
        ((∑ p ∈ U, (a (leftLabel p) : ℂ) • pauliObservable p) ⊗ₖ (1 : RegisterMatrix 1)) := by
  ext i j
  obtain ⟨⟨u,v⟩,rfl⟩ := productIndex.surjective i
  obtain ⟨⟨x,y⟩,rfl⟩ := productIndex.surjective j
  simp only [left_observable,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul,mul_assoc]

private theorem reindex_sum_right (V : Finset (PauliLabel 1)) (a : PauliLabel 3 → ℝ) :
    (∑ p ∈ V, (a (rightLabel p) : ℂ) • pauliObservable (rightLabel p)) =
      Matrix.reindex productIndex productIndex
        ((1 : RegisterMatrix 2) ⊗ₖ (∑ p ∈ V, (a (rightLabel p) : ℂ) • pauliObservable p)) := by
  ext i j
  obtain ⟨⟨u,v⟩,rfl⟩ := productIndex.surjective i
  obtain ⟨⟨x,y⟩,rfl⟩ := productIndex.surjective j
  simp only [right_observable,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_left_comm]

/-- For aligned omissions with activity confined to either the first two
qubits or the third qubit, any UDP family is also UDA. -/
theorem pauliUDA_of_separated_three_active_support {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S)
    (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2)
    (hloc : ∀ p ∈ threeActiveFrequencySupport S L,
      (∃ u : PauliLabel 2, p = Fin.append u (0 : PauliLabel 1)) ∨
      (∃ v : PauliLabel 1, p = Fin.append 0 v)) :
    pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,hRank⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let T := threeActiveFrequencySupport S L
  obtain ⟨K,hK,_,hPos,a,hEq⟩ := three_active_frequency_aggregate hH hpos hRank hform L
  change K = ∑ p ∈ T, (a p : ℂ) • pauliObservable p at hEq
  let U : Finset (PauliLabel 2) := univ.filter fun p => leftLabel p ∈ T
  let V : Finset (PauliLabel 1) := univ.filter fun p => rightLabel p ∈ T
  have hz : (0 : PauliLabel 3) ∉ T := by simp [T,threeActiveFrequencySupport]
  have hzeroL : leftLabel 0 = 0 := by
    ext i
    refine Fin.addCases (m := 2) (n := 1) ?_ ?_ i <;>
      intro j <;> simp [leftLabel,Fin.append_left,Fin.append_right]
  have hzeroR : rightLabel 0 = 0 := hzeroL
  have hU : (0 : PauliLabel 2) ∉ U := by simpa [U,hzeroL] using hz
  have hV : (0 : PauliLabel 1) ∉ V := by simpa [V,hzeroR] using hz
  have hd : Disjoint (U.image leftLabel) (V.image rightLabel) := by
    rw [Finset.disjoint_left]
    rintro p hp hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hq
    exact hU (left_right_labels u v he.symm ▸ hu)
  have ht : T = U.image leftLabel ∪ V.image rightLabel := by
    ext p
    constructor
    · intro hp
      rcases hloc p hp with ⟨u,rfl⟩ | ⟨v,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u,Finset.mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨v,Finset.mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩)
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hu).2
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hv).2
  let A := ∑ p ∈ U, (a (leftLabel p) : ℂ) • pauliObservable p
  let B := ∑ p ∈ V, (a (rightLabel p) : ℂ) • pauliObservable p
  have hsplit : K = Matrix.reindex productIndex productIndex
      (A ⊗ₖ (1 : RegisterMatrix 1) + (1 : RegisterMatrix 2) ⊗ₖ B) := by
    rw [hEq,ht,Finset.sum_union hd,
      Finset.sum_image (fun i _ j _ h => leftLabel_injective h),
      Finset.sum_image (fun i _ j _ h => rightLabel_injective h),
      reindex_sum_left,reindex_sum_right]
    rfl
  have hAP : A.IsHermitian := sum_hermitian _ _
  have hBP : B.IsHermitian := sum_hermitian _ _
  have hAt : A.trace = 0 := trace_sum_nonidentity _ hU _
  have hBt : B.trace = 0 := trace_sum_nonidentity _ hV _
  let hM := hsplit ▸ hK
  have hpos' : positiveCount hM = 1 := by cases hsplit; exact hPos
  exact positiveCount_kronecker_sum_ne_one productIndex hAP hBP hAt hBt
    (by simp [Fintype.card_pi]) (by simp [Fintype.card_pi]) hM hpos'

end PauliTomography

#print axioms PauliTomography.pauliUDA_of_separated_three_active_support
