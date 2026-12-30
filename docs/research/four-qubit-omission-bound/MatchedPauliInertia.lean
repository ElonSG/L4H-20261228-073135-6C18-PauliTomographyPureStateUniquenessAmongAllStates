import DisjointPairEnergy

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace PauliTomography

theorem realTraceSquare {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H * H).trace.re = ∑ i, hH.eigenvalues i ^ 2 := by
  let U := hH.eigenvectorUnitary
  let D := diagonal fun i => (hH.eigenvalues i : ℂ)
  have hD : H = Unitary.conjStarAlgAut ℂ _ U D := hH.spectral_theorem
  conv_lhs => rw [hD]
  rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]

private theorem traceSquare_lt_of_onePositive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (htrace : H.trace = 0)
    (hpos : positiveCount hH = 1) (hrank : 2 < H.rank)
    (j : ι) (hj : 0 < hH.eigenvalues j) :
    (H * H).trace.re < 2 * hH.eigenvalues j ^ 2 := by
  classical
  let f := hH.eigenvalues
  have hf : ∑ i, f i = 0 := by
    have ht := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simpa [htrace, f] using ht.symm
  have hone : ∀ i, i ≠ j → f i ≤ 0 := by
    intro i hij
    by_contra! hi
    have hn : 1 < Fintype.card { i // 0 < f i } :=
      Fintype.one_lt_card_iff.mpr ⟨⟨i, hi⟩, ⟨j, hj⟩, fun h => hij (congrArg Subtype.val h)⟩
    change 1 < positiveCount hH at hn
    omega
  have hneg := rank_eq_positiveCount_add_negativeCount hH
  rw [hpos] at hneg
  have hcnt : 1 < Fintype.card { i // f i < 0 } := by
    change 1 < negativeCount hH
    omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hcnt
  let s := Finset.univ.erase j
  let g (i : ι) := -f i
  have hg : ∀ i ∈ s, 0 ≤ g i := fun i hi => neg_nonneg.mpr (hone i (Finset.ne_of_mem_erase hi))
  have hx : x.val ∈ s := Finset.mem_erase.mpr
    ⟨fun h => hj.not_gt (h ▸ x.property), Finset.mem_univ _⟩
  have hy : y.val ∈ s := Finset.mem_erase.mpr
    ⟨fun h => hj.not_gt (h ▸ y.property), Finset.mem_univ _⟩
  have hyx : y.val ∈ s.erase x.val :=
    Finset.mem_erase.mpr ⟨fun h => hxy (Subtype.ext h.symm), hy⟩
  have htail : 0 < ∑ i ∈ s.erase x.val, g i :=
    (neg_pos.mpr y.property).trans_le (Finset.single_le_sum
      (fun i hi => hg i (Finset.mem_of_mem_erase hi)) hyx)
  have htailSq := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := s.erase x.val) (f := g) (fun i hi => hg i (Finset.mem_of_mem_erase hi))
  have hs : (∑ i ∈ s, g i ^ 2) < (∑ i ∈ s, g i) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ hx, ← Finset.sum_erase_add _ _ hx]
    have hxpos : 0 < g x.val := neg_pos.mpr x.property
    nlinarith [mul_pos htail hxpos]
  have hsum : (∑ i ∈ s, g i) = f j := by
    dsimp [g, s]
    rw [Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ j), hf]
    ring
  rw [hsum] at hs
  change (∑ i ∈ s, (-f i)^2) < f j ^ 2 at hs
  simp only [neg_sq] at hs
  rw [realTraceSquare hH, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact (show (∑ i ∈ s, f i ^ 2) + f j ^ 2 < 2 * f j ^ 2 by linarith)

theorem pauliSquareTrace {n : ℕ} (s : Finset (PauliLabel n)) (a : PauliLabel n → ℝ) :
    let H := ∑ q ∈ s, (a q : ℂ) • pauliObservable q
    (H * H).trace.re = (2 : ℝ)^n * ∑ q ∈ s, a q ^ 2 := by
  classical
  have horth : ∀ p q : PauliLabel n, (pauliObservable p * pauliObservable q).trace =
      if p = q then (2 : ℂ)^n else 0 := pauliTraceOrthogonal n
  have hpow : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by norm_cast
  dsimp
  simp [Matrix.sum_mul,
    Matrix.trace_sum, Matrix.trace_smul, horth, Finset.mul_sum, pow_two,
    mul_assoc, mul_comm, hpow]

/-- Each eigenvalue is bounded in square by the coefficient energy
and the number of disjoint anticommuting pairs. -/
theorem matched_pauli_eigenvalue_sq_le {n : ℕ}
    (s : Finset (PauliLabel n)) (a : PauliLabel n → ℝ)
    {H : RegisterMatrix n} (hH : H.IsHermitian)
    (hform : H = ∑ p ∈ s, (a p : ℂ) • pauliObservable p)
    (k : ℕ) (e : Fin k × Bool ↪ PauliLabel n) (he : ∀ z, e z ∈ s)
    (hpair : ∀ i, pauliObservable (e (i, false)) * pauliObservable (e (i, true)) +
      pauliObservable (e (i, true)) * pauliObservable (e (i, false)) = 0)
    (j : QubitIndex n) : hH.eigenvalues j ^ 2 ≤
      (∑ p ∈ s, a p ^ 2) * ((s.card : ℝ) - k) := by
  classical
  let v : QubitIndex n → ℂ := hH.eigenvectorBasis j
  have hv : star v ⬝ᵥ v = 1 := by
    change star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (⇑(hH.eigenvectorBasis j)) = 1
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, (orthonormal_iff_ite.mp
      hH.eigenvectorBasis.orthonormal), ite_eq_left rfl]
  let x (p : PauliLabel n) := vectorExpectation v (pauliObservable p)
  have hunit (p : PauliLabel n) : x p ^ 2 ≤ 1 :=
    vectorExpectation_involution_sq_le v hv _ (observable_isHermitian p) (observable_square p)
  have hbound := sum_sq_le_card_sub_pairs s x k e he (fun p _ => hunit p)
    (fun i => vectorExpectation_anticommuting_sq_le v hv _ _
      (observable_isHermitian _) (observable_isHermitian _)
      (observable_square _) (observable_square _) (hpair i))
  have hval : vectorExpectation v H = hH.eigenvalues j := by
    unfold vectorExpectation
    have hvec : H *ᵥ v = (hH.eigenvalues j : ℂ) • v := by
      exact hH.mulVec_eigenvectorBasis j
    rw [hvec, dotProduct_smul, hv, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hlin : (∑ p ∈ s, a p * x p) = hH.eigenvalues j := by
    rw [← hval]
    conv_rhs => rw [hform]
    exact (vectorExpectation_sum v s a pauliObservable).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a x
  rw [hlin] at hcs
  let A := ∑ p ∈ s, a p ^ 2
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound hA₀)

/-- An anticommutation matching improves the strict lower bound on the
number of allowed Pauli labels by one per pair. -/
theorem matched_support_gt_half_dimension {n : ℕ}
    (s : Finset (PauliLabel n)) (a : PauliLabel n → ℝ)
    {H : RegisterMatrix n} (hH : H.IsHermitian)
    (hform : H = ∑ p ∈ s, (a p : ℂ) • pauliObservable p)
    (htrace : H.trace = 0) (hpos : positiveCount hH = 1) (hrank : 2 < H.rank)
    (k : ℕ) (e : Fin k × Bool ↪ PauliLabel n) (he : ∀ z, e z ∈ s)
    (hpair : ∀ i, pauliObservable (e (i, false)) * pauliObservable (e (i, true)) +
      pauliObservable (e (i, true)) * pauliObservable (e (i, false)) = 0) :
    (2 : ℝ)^n + 2 * (k : ℝ) < 2 * (s.card : ℝ) := by
  classical
  have hex : 0 < Fintype.card {i // 0 < hH.eigenvalues i} := by
    change 0 < positiveCount hH
    omega
  obtain ⟨j, hj⟩ := Fintype.card_pos_iff.mp hex
  let A := ∑ p ∈ s, a p ^ 2
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hup := matched_pauli_eigenvalue_sq_le s a hH hform k e he hpair j
  change hH.eigenvalues j ^ 2 ≤ A * ((s.card : ℝ) - k) at hup
  have hA : 0 < A := by
    by_contra! h
    rw [le_antisymm h hA₀, zero_mul] at hup
    exact (sq_pos_of_pos hj).not_ge hup
  have hlow := traceSquare_lt_of_onePositive hH htrace hpos hrank j hj
  have hexact : (H * H).trace.re = (2 : ℝ)^n * A := by
    rw [hform]
    exact pauliSquareTrace s a
  rw [hexact] at hlow
  have hh : (2 : ℝ)^n * A < (2 * ((s.card : ℝ) - k)) * A := by
    nlinarith
  have := (mul_lt_mul_iff_left₀ hA).mp hh
  linarith

/-- With three disjoint anticommuting pairs, an obstruction on four qubits
requires at least twelve Pauli labels. -/
theorem four_qubit_support_ge_twelve_of_three_pairs
    (s : Finset (PauliLabel 4)) (a : PauliLabel 4 → ℝ)
    {H : RegisterMatrix 4} (hH : H.IsHermitian)
    (hform : H = ∑ p ∈ s, (a p : ℂ) • pauliObservable p)
    (htrace : H.trace = 0) (hpos : positiveCount hH = 1) (hrank : 2 < H.rank)
    (e : Fin 3 × Bool ↪ PauliLabel 4) (he : ∀ z, e z ∈ s)
    (hpair : ∀ i, pauliObservable (e (i, false)) * pauliObservable (e (i, true)) +
      pauliObservable (e (i, true)) * pauliObservable (e (i, false)) = 0) :
    12 ≤ s.card := by
  have h := matched_support_gt_half_dimension s a hH hform htrace hpos hrank 3 e he hpair
  norm_num at h
  have hc : (11 : ℝ) < (s.card : ℝ) := by linarith
  exact_mod_cast hc

end PauliTomography

#print axioms PauliTomography.matched_pauli_eigenvalue_sq_le
#print axioms PauliTomography.matched_support_gt_half_dimension
#print axioms PauliTomography.four_qubit_support_ge_twelve_of_three_pairs
