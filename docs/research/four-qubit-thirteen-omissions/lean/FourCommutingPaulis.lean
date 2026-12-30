import ThreeActiveFourTerms
import AmbientCentralPair

open Matrix Finset

namespace PauliTomography

private theorem pauli_commuting_span_le_orthogonal {n k : ℕ} (v : Fin k → BinaryPauli n)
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

private theorem sum_zero_implies_eq {n : ℕ} {a b : BinaryPauli n} (hne : a ≠ b) (h : a + b = 0) : False := by
  apply hne
  have h2 (x : BinaryPauli n) : x + x = 0 := by
    funext i
    exact (show ∀ x : ZMod 2 × ZMod 2, x + x = 0 by decide) (x i)
  calc
    a = a + (b + b) := by rw [h2,add_zero]
    _ = b := by rw [← add_assoc,h,zero_add]

/-- A commuting family of four distinct nonidentity three-qubit Paulis
has either a zero-sum triple or zero total binary sum. -/
theorem commuting_four_has_binary_relation (u : Fin 4 → PauliLabel 3)
    (hu : Function.Injective u) (hzero : ∀ i, u i ≠ 0)
    (hc : ∀ i j, commutationPairing (u i) (u j) = 0) :
    (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ pauliLabelAdd (u i) (u j) = u k) ∨
    (∑ i, frozenBinaryEquiv 3 (u i)) = 0 := by
  let v (i : Fin 4) := frozenBinaryEquiv 3 (u i)
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hcomm (i j : Fin 4) : frozenBinaryPairing (v i) (v j) = 0 := by
    rw [← commutationPairing_eq_binary]
    exact hc i j
  have hIso : W ≤ (pauliBilinForm 3).orthogonal W := pauli_commuting_span_le_orthogonal v hcomm
  have hle := Submodule.finrank_mono hIso
  have hcard : Module.finrank (ZMod 2) ((pauliBilinForm 3).orthogonal W) =
      6 - Module.finrank (ZMod 2) W := by
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 3),binary_finrank]
  rw [hcard] at hle
  have hdep : ¬ LinearIndependent (ZMod 2) v := by
    intro hind
    have hfin := finrank_span_eq_card hind
    simp only [Fintype.card_fin] at hfin
    change Module.finrank (ZMod 2) W = 4 at hfin
    omega
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hnonnull (i : Fin 4) : v i ≠ 0 := by
    intro h
    apply hzero i
    apply (frozenBinaryEquiv 3).injective
    exact h
  have hvne {i j : Fin 4} (hne : i ≠ j) : v i ≠ v j := fun h => hne (hu ((frozenBinaryEquiv 3).injective h))
  have htriple (i j k : Fin 4) (hnij : i ≠ j) (hnik : i ≠ k) (hnjk : j ≠ k)
      (he : v i + v j + v k = 0) :
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ pauliLabelAdd (u i) (u j) = u k := by
    refine ⟨i,j,k,hnij,hnik,hnjk,?_⟩
    apply (frozenBinaryEquiv 3).injective
    rw [frozenBinaryEquiv_add]
    by_contra h
    exact sum_zero_implies_eq h he
  rw [Fin.sum_univ_four] at hg ⊢
  have hf : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hf (g 0) with h0 | h0 <;> rcases hf (g 1) with h1 | h1 <;>
    rcases hf (g 2) with h2 | h2 <;> rcases hf (g 3) with h3 | h3 <;>
    simp only [h0,h1,h2,h3,zero_smul,one_smul,add_zero,zero_add] at hg
  · fin_cases i <;> contradiction
  · exact (hnonnull 3 hg).elim
  · exact (hnonnull 2 hg).elim
  · exact (sum_zero_implies_eq (hvne (by decide : (2 : Fin 4) ≠ 3)) hg).elim
  · exact (hnonnull 1 hg).elim
  · exact (sum_zero_implies_eq (hvne (by decide : (1 : Fin 4) ≠ 3)) hg).elim
  · exact (sum_zero_implies_eq (hvne (by decide : (1 : Fin 4) ≠ 2)) hg).elim
  · exact Or.inl (htriple 1 2 3 (by decide) (by decide) (by decide) hg)
  · exact (hnonnull 0 hg).elim
  · exact (sum_zero_implies_eq (hvne (by decide : (0 : Fin 4) ≠ 3)) hg).elim
  · exact (sum_zero_implies_eq (hvne (by decide : (0 : Fin 4) ≠ 2)) hg).elim
  · exact Or.inl (htriple 0 2 3 (by decide) (by decide) (by decide) hg)
  · exact (sum_zero_implies_eq (hvne (by decide : (0 : Fin 4) ≠ 1)) hg).elim
  · exact Or.inl (htriple 0 1 3 (by decide) (by decide) (by decide) hg)
  · exact Or.inl (htriple 0 1 2 (by decide) (by decide) (by decide) hg)
  · exact Or.inr hg

private theorem four_index_equiv_from_triple (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ e : Fin 4 ≃ Fin 4, e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  classical
  have h : ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
    have hex : ∀ i j k : Fin 4, ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k := by decide
    exact hex i j k
  obtain ⟨m,hmi,hmj,hmk⟩ := h
  let f : Fin 4 → Fin 4 := ![i,j,k,m]
  have hinj : Function.Injective f := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [f, eq_comm]
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,rfl,rfl,rfl⟩

/-- On three active qubits, at most four distinct nonidentity directions
can support a traceless one-positive Pauli matrix only if all four
are nonzero terms, commute and sum to zero in binary coordinates. -/
theorem three_active_small_support_forces_affine_quartet
    (s : Finset (PauliLabel 3)) (a : PauliLabel 3 → ℝ) {H : RegisterMatrix 3}
    (hH : H.IsHermitian) (hform : H = ∑ p ∈ s, (a p : ℂ) • pauliObservable p)
    (htrace : H.trace = 0) (hpos : positiveCount hH = 1)
    (hcard : s.card ≤ 4) (hzero : (0 : PauliLabel 3) ∉ s) (ha : ∀ p ∈ s, a p ≠ 0) :
    s.card = 4 ∧ H.rank = 2 ∧
      (∀ p ∈ s, ∀ q ∈ s, commutationPairing p q = 0) ∧
      (∑ p ∈ s, frozenBinaryEquiv 3 p) = 0 := by
  classical
  obtain ⟨hfour,hrank,hcomm⟩ := three_active_four_term_one_positive s a hH hform htrace hpos hcard
  refine ⟨hfour,hrank,hcomm,?_⟩
  let e : Fin 4 ≃ s := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,hfour])
  let u (i : Fin 4) := (e i).val
  have hu : Function.Injective u := fun i j h => e.injective (Subtype.ext h)
  have hut (i : Fin 4) : u i ∈ s := (e i).property
  have hne (i : Fin 4) : u i ≠ 0 := fun h => hzero (h ▸ hut i)
  have hc (i j : Fin 4) : commutationPairing (u i) (u j) = 0 := hcomm _ (hut i) _ (hut j)
  rcases commuting_four_has_binary_relation u hu hne hc with h | h
  · obtain ⟨i,j,k,hij,hik,hjk,hsum⟩ := h
    obtain ⟨f,hf0,hf1,hf2⟩ := four_index_equiv_from_triple i j k hij hik hjk
    let w := u ∘ f
    have hwu : Function.Injective w := hu.comp f.injective
    have hw (i : Fin 4) : w i ∈ s := hut (f i)
    have hsum' : pauliLabelAdd (w 0) (w 1) = w 2 := by simpa [w,hf0,hf1,hf2] using hsum
    have hnonzero := cubic_trace_if_three_sum_zero w hwu (fun i => hne (f i))
      (fun i j => hcomm _ (hw i) _ (hw j)) hsum' (fun i => a (w i)) (fun i => ha _ (hw i))
    have hmatrix : H = ∑ t, (a (w t) : ℂ) • pauliObservable (w t) := by
      rw [hform, ← Finset.sum_coe_sort]
      exact ((f.trans e).sum_comp fun q : s => (a q.val : ℂ) • pauliObservable q.val).symm
    have hcubic := cubic_trace_of_rank_two_one_positive hH hrank hpos htrace
    rw [hmatrix] at hcubic
    exact (hnonzero hcubic).elim
  · rw [← Finset.sum_coe_sort]
    exact (e.sum_comp fun q : s => frozenBinaryEquiv 3 q.val).symm.trans h

end PauliTomography

#print axioms PauliTomography.commuting_four_has_binary_relation
#print axioms PauliTomography.three_active_small_support_forces_affine_quartet
