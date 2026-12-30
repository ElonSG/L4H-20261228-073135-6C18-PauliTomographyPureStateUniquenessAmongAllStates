import RankSixAggregateCertificate
import SpectralSquareRigidity

open Matrix Finset

namespace PauliTomography

private theorem square_trace_le_two_of_one_positive {n : ℕ} {H : RegisterMatrix n}
    (hH : H.IsHermitian) (htr : H.trace = 0)
    (hpos : positiveCount hH = 1) (i : QubitIndex n) (hi : 0 < hH.eigenvalues i) :
    (H * H).trace.re ≤ 2 * hH.eigenvalues i ^ 2 := by
  classical
  let v := hH.eigenvalues
  let t := Finset.univ.erase i
  have hnonpos (j : QubitIndex n) (hj : j ≠ i) : v j ≤ 0 := by
    by_contra! h
    have hp : Fintype.card {k // 0 < v k} ≤ 1 := hpos.le
    have he := Fintype.card_le_one_iff.mp hp ⟨j,h⟩ ⟨i,hi⟩
    exact hj (congrArg Subtype.val he)
  have hsum : (∑ j, v j) = 0 := by
    rw [← trace_re_eq_eigenvalue_sum hH,htr,Complex.zero_re]
  have htrace : ∑ j ∈ t, -v j = v i := by
    unfold t
    rw [Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum]
    ring
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := t) (f := fun j => -v j)
    (fun j hj => neg_nonneg.mpr (hnonpos j (Finset.ne_of_mem_erase hj)))
  rw [htrace] at hs
  simp only [neg_sq] at hs
  rw [square_trace_re_eq_eigenvalue_square_sum hH, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  change (∑ j ∈ t, v j ^ 2) + v i ^ 2 ≤ _
  linarith

/-- On three active qubits a one-positive traceless Pauli combination on
at most four labels has rank two and uses four pairwise commuting labels. -/
theorem three_active_four_term_one_positive
    (s : Finset (PauliLabel 3)) (a : PauliLabel 3 → ℝ) {H : RegisterMatrix 3}
    (hH : H.IsHermitian) (hform : H = ∑ p ∈ s, (a p : ℂ) • pauliObservable p)
    (htrace : H.trace = 0) (hpos : positiveCount hH = 1) (hcard : s.card ≤ 4) :
    s.card = 4 ∧ H.rank = 2 ∧ ∀ p ∈ s, ∀ q ∈ s, commutationPairing p q = 0 := by
  classical
  have hi : Nonempty {i // 0 < hH.eigenvalues i} := Fintype.card_pos_iff.mp (by
    change 0 < positiveCount hH
    omega)
  obtain ⟨⟨i,hi⟩⟩ := hi
  let A := ∑ p ∈ s, a p ^ 2
  let nilPairs : Fin 0 × Bool ↪ PauliLabel 3 :=
    ⟨fun z => Fin.elim0 z.1, fun z _ => Fin.elim0 z.1⟩
  have hup := matched_pauli_eigenvalue_sq_le s a hH hform 0 nilPairs
    (fun z => Fin.elim0 z.1) (fun z => Fin.elim0 z) i
  norm_num only [Nat.cast_zero] at hup
  change hH.eigenvalues i ^ 2 ≤ A * ((s.card : ℝ) - 0) at hup
  have hA : 0 < A := by
    have hnonneg : 0 ≤ A := Finset.sum_nonneg (fun p _ => sq_nonneg _)
    by_contra! h
    rw [le_antisymm h hnonneg,zero_mul] at hup
    exact (sq_pos_of_pos hi).not_ge hup
  have hs := square_trace_le_two_of_one_positive hH htrace hpos i hi
  have he : (H * H).trace.re = 8 * A := by
    rw [hform]
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using pauliSquareTrace s a
  rw [he] at hs
  have hcard' : (4 : ℝ) ≤ s.card := by
    apply (mul_le_mul_iff_right₀ hA).mp
    nlinarith
  have hs4 : s.card = 4 := by exact_mod_cast (show (s.card : ℝ) = 4 by
    exact (by exact_mod_cast hcard : (s.card : ℝ) ≤ 4).antisymm hcard')
  have hnz : H ≠ 0 := by
    intro h
    have hz := hH.eigenvalues_eq_zero_iff.mpr h
    exact hi.ne' (congrFun hz i)
  have hrlo : 2 ≤ H.rank := by
    have hneg := (positive_negative_counts_pos hH htrace hnz).2
    have h := rank_eq_positiveCount_add_negativeCount hH
    omega
  have hrhi : H.rank ≤ 2 := by
    by_contra! h
    have ht := matched_support_gt_half_dimension s a hH hform htrace hpos h
      0 nilPairs (fun z => Fin.elim0 z.1) (fun z => Fin.elim0 z)
    rw [hs4] at ht
    norm_num at ht
  refine ⟨hs4,hrlo.antisymm' hrhi,?_⟩
  intro p hp q hq
  by_contra! hne
  have hpq : p ≠ q := fun he => hne (he ▸ commutationPairing_diag p)
  let pair : Fin 1 × Bool ↪ PauliLabel 3 :=
    ⟨fun x => if x.2 then q else p, by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      have hi : i = j := Subsingleton.elim _ _
      subst j
      cases b <;> cases c
      · rfl
      · exact (hpq h).elim
      · exact (hpq h.symm).elim
      · rfl⟩
  have ht := matched_pauli_eigenvalue_sq_le s a hH hform 1 pair
    (by rintro ⟨_,b⟩; cases b; exacts [hp,hq])
    (fun _ => observables_anticommute_of_nonzero_pairing p q hne) i
  norm_num only [Nat.cast_one] at ht
  change hH.eigenvalues i ^ 2 ≤ A * ((s.card : ℝ) - 1) at ht
  rw [hs4] at ht
  norm_num at ht
  nlinarith

private theorem commuting_matrix_pair {n : ℕ} (p q : PauliLabel n) (h : commutationPairing p q = 0) :
    pauliObservable p * pauliObservable q = pauliObservable q * pauliObservable p := by
  have hs : pauliProductSign p q = 1 := by
    rw [frozenBinaryPairing_sign,← commutationPairing_eq_binary,h]
    norm_num
  simpa [hs] using observable_swap p q

theorem cubic_trace_of_rank_two_one_positive {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian)
    (hrank : H.rank = 2) (hpos : positiveCount hH = 1) (htrace : H.trace = 0) :
    ((H * H) * H).trace = 0 := by
  classical
  let v := hH.eigenvalues
  have hp : Fintype.card {i // 0 < v i} = 1 := hpos
  have hn : Fintype.card {i // v i < 0} = 1 := by
    have ht := rank_eq_positiveCount_add_negativeCount hH
    change negativeCount hH = 1
    omega
  have hposEx : Nonempty {i // 0 < v i} := Fintype.card_pos_iff.mp (by omega)
  have hnegEx : Nonempty {i // v i < 0} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨i,hi⟩⟩ := hposEx
  obtain ⟨⟨j,hj⟩⟩ := hnegEx
  have hne : i ≠ j := fun h => hi.not_gt (h ▸ hj)
  have hz (k : QubitIndex n) (hk : k ≠ i) (hk' : k ≠ j) : v k = 0 := by
    have hl : ¬(0 < v k) := fun h => hk (congrArg Subtype.val (Fintype.card_le_one_iff.mp hp.le ⟨k,h⟩ ⟨i,hi⟩))
    have hu : ¬(v k < 0) := fun h => hk' (congrArg Subtype.val (Fintype.card_le_one_iff.mp hn.le ⟨k,h⟩ ⟨j,hj⟩))
    exact (le_of_not_gt hl).antisymm (le_of_not_gt hu)
  have hsum {R : Type} [AddCommMonoid R] (f : ℝ → R) (hzero : f 0 = 0) :
      (∑ k, f (v k)) = f (v i) + f (v j) := by
    have hterm (k : QubitIndex n) :
        f (v k) = (if k = i then f (v i) else 0) + (if k = j then f (v j) else 0) := by
      by_cases hk : k = i
      · subst k
        rw [ite_eq_left (show i = i from rfl), ite_eq_right hne, add_zero]
      · by_cases hk' : k = j
        · subst k
          rw [ite_eq_right (Ne.symm hne), ite_eq_left (show j = j from rfl), zero_add]
        · rw [ite_eq_right hk, ite_eq_right hk', hz k hk hk', hzero, zero_add]
    rw [show (∑ k, f (v k)) =
      ∑ k, ((if k = i then f (v i) else 0) + (if k = j then f (v j) else 0)) from
      Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
    simp
  have hv : v j = -v i := by
    have hh := trace_re_eq_eigenvalue_sum hH
    change H.trace.re = ∑ k, v k at hh
    have hsum' : (∑ k, v k) = v i + v j := hsum (fun t : ℝ => t) rfl
    rw [htrace,Complex.zero_re, hsum'] at hh
    exact eq_neg_of_add_eq_zero_right hh.symm
  let U := hH.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (RegisterMatrix n) U
  let D := Matrix.diagonal (fun i => (v i : ℂ))
  have hD : H = C D := hH.spectral_theorem
  have ht (M : RegisterMatrix n) : (C M).trace = M.trace := by
    unfold C
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  conv_lhs => rw [hD, ← map_mul, ← map_mul, ht]
  unfold D
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  rw [show (∑ k, (v k : ℂ) * (v k : ℂ) * (v k : ℂ)) = ∑ k, (v k : ℂ) ^ 3 by
    apply Finset.sum_congr rfl
    intro k _
    ring]
  have hb : (∑ k, (v k : ℂ)^3) = (v i : ℂ)^3 + (v j : ℂ)^3 :=
    hsum (fun t => (t : ℂ)^3) (by norm_num)
  rw [hb,hv]
  push_cast
  ring

private theorem zero_label_trace {n : ℕ} (p : PauliLabel n) :
    (pauliObservable p).trace = if p = 0 then (2 : ℂ)^n else 0 := by
  have h := pauliTraceOrthogonal n (0 : PauliLabel n) p
  rw [show pauliObservable (0 : PauliLabel n) = 1 from pauliObservable_identity, Matrix.one_mul] at h
  simpa [eq_comm] using h

private theorem binaryEquiv_zero (n : ℕ) : frozenBinaryEquiv n (0 : PauliLabel n) = 0 := by
  funext i
  rfl

private theorem label_self_add {n : ℕ} (p : PauliLabel n) : pauliLabelAdd p p = 0 := by
  have h : ∀ a : Fin 4, pauliLetterAdd a a = 0 := by decide
  exact funext fun i => h (p i)

private theorem letter_zero_add {n : ℕ} (p : PauliLabel n) : pauliLabelAdd 0 p = p := by
  funext i
  simp [pauliLabelAdd,pauliLetterAdd]

private theorem nonzero_of_binary_ne_zero {n : ℕ} {p : PauliLabel n}
    (h : frozenBinaryEquiv n p ≠ 0) : p ≠ 0 := fun he => h (he.symm ▸ binaryEquiv_zero n)

private theorem product_trace_different_labels_zero {n : ℕ} (p q : PauliLabel n)
    (hne : p ≠ q) :
    (pauliObservable p * pauliObservable q).trace = 0 := by
  have h := pauliTraceOrthogonal n p q
  rwa [ite_eq_right hne] at h

private theorem four_finset_cubic_polynomial
    (l : Fin 4 → Fin 4 → Fin 4 → ℂ) (v : Fin 4 → ℂ) (q : ℂ)
    (hperm₁ : ∀ i j k, l i j k = l j i k) (hperm₂ : ∀ i j k, l i j k = l i k j)
    (hrepeat₁ : ∀ i j, l i i j = 0) (hrepeat₂ : ∀ i j, l i j i = 0) (hrepeat₃ : ∀ i j, l i j j = 0)
    (h012 : l 0 1 2 = q) (h013 : l 0 1 3 = 0) (h023 : l 0 2 3 = 0) (h123 : l 1 2 3 = 0) :
    (∑ i, ∑ j, ∑ k, v i * (v j * (v k * l i j k))) =
    6 * v 0 * v 1 * v 2 * q := by
  simp only [Fin.sum_univ_four, hrepeat₁,hrepeat₂,hrepeat₃, h012,h013,h023,h123,
    show l 0 2 1 = _ from (hperm₂ 0 2 1).trans h012,
    show l 1 0 2 = _ from (hperm₁ 1 0 2).trans h012,
    show l 1 2 0 = _ from (hperm₂ 1 2 0).trans ((hperm₁ 1 0 2).trans h012),
    show l 2 0 1 = _ from (hperm₁ 2 0 1).trans ((hperm₂ 0 2 1).trans h012),
    show l 2 1 0 = _ from (hperm₁ 2 1 0).trans ((hperm₂ 1 2 0).trans ((hperm₁ 1 0 2).trans h012)),
    show l 0 3 1 = _ from (hperm₂ 0 3 1).trans h013,
    show l 1 0 3 = _ from (hperm₁ 1 0 3).trans h013,
    show l 1 3 0 = _ from (hperm₂ 1 3 0).trans ((hperm₁ 1 0 3).trans h013),
    show l 3 0 1 = _ from (hperm₁ 3 0 1).trans ((hperm₂ 0 3 1).trans h013),
    show l 3 1 0 = _ from (hperm₁ 3 1 0).trans ((hperm₂ 1 3 0).trans ((hperm₁ 1 0 3).trans h013)),
    show l 0 3 2 = _ from (hperm₂ 0 3 2).trans h023,
    show l 2 0 3 = _ from (hperm₁ 2 0 3).trans h023,
    show l 2 3 0 = _ from (hperm₂ 2 3 0).trans ((hperm₁ 2 0 3).trans h023),
    show l 3 0 2 = _ from (hperm₁ 3 0 2).trans ((hperm₂ 0 3 2).trans h023),
    show l 3 2 0 = _ from (hperm₁ 3 2 0).trans ((hperm₂ 2 3 0).trans ((hperm₁ 2 0 3).trans h023)),
    show l 1 3 2 = _ from (hperm₂ 1 3 2).trans h123,
    show l 2 1 3 = _ from (hperm₁ 2 1 3).trans h123,
    show l 2 3 1 = _ from (hperm₂ 2 3 1).trans ((hperm₁ 2 1 3).trans h123),
    show l 3 1 2 = _ from (hperm₁ 3 1 2).trans ((hperm₂ 1 3 2).trans h123),
    show l 3 2 1 = _ from (hperm₁ 3 2 1).trans ((hperm₂ 2 3 1).trans ((hperm₁ 2 1 3).trans h123)),
    mul_zero, add_zero, zero_add]
  ring

private theorem trace_cubic_pauli_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Fin 4 → ℂ) (O : Fin 4 → Matrix ι ι ℂ) :
    let H := ∑ i, v i • O i
    ((H * H) * H).trace =
      ∑ i, ∑ j, ∑ k, v i * (v j * (v k * ((O k * O j) * O i).trace)) := by
  dsimp
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

theorem cubic_trace_if_three_sum_zero {n : ℕ}
    (u : Fin 4 → PauliLabel n) (hu : Function.Injective u) (hzero : ∀ i, u i ≠ 0)
    (hc : ∀ i j, commutationPairing (u i) (u j) = 0)
    (hsum : pauliLabelAdd (u 0) (u 1) = u 2)
    (a : Fin 4 → ℝ) (ha : ∀ i, a i ≠ 0) :
    let H := ∑ i, (a i : ℂ) • pauliObservable (u i)
    ((H * H) * H).trace ≠ 0 := by
  classical
  let O (i : Fin 4) := pauliObservable (u i)
  have hO (i j : Fin 4) : O i * O j = O j * O i := commuting_matrix_pair _ _ (hc i j)
  have hsq (i : Fin 4) : O i * O i = 1 := frozen_observable_square _
  have htrace (i : Fin 4) : (O i).trace = 0 := by rw [zero_label_trace,ite_eq_right (hzero i)]
  have hpair := observable_product (u 0) (u 1)
  rw [hsum] at hpair
  have hp : O 0 * O 1 = pauliProductPhase (u 0) (u 1) • O 2 := hpair
  let c := pauliProductPhase (u 0) (u 1)
  have hc0 : c ≠ 0 := pauliProductPhase_ne_zero _ _
  let l (i j k : Fin 4) := ((O i * O j) * O k).trace
  have hperm₁ (i j k : Fin 4) : l i j k = l j i k := by unfold l; rw [hO i j]
  have hperm₂ (i j k : Fin 4) : l i j k = l i k j := by unfold l; rw [Matrix.mul_assoc, hO j k, ← Matrix.mul_assoc]
  have h012 : l 0 1 2 = (2 : ℂ)^n * c := by
    unfold l c
    rw [hp, Matrix.smul_mul, hsq, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
    have hcard : (Fintype.card (QubitIndex n) : ℂ) = (2 : ℂ)^n := by
      simp
    rw [hcard, mul_comm]
  have h013 : l 0 1 3 = 0 := by
    unfold l
    rw [hp,Matrix.smul_mul,Matrix.trace_smul,
      product_trace_different_labels_zero _ _ (fun he => (by decide : (2 : Fin 4) ≠ 3) (hu he)),smul_zero]
  have h023 : l 0 2 3 = 0 := by
    have hre : O 0 * O 1 * O 0 = c • (O 2 * O 0) := by
      rw [hp, Matrix.smul_mul]
    have hEq : c • (O 0 * O 2) = O 1 := by
      rw [hO 0 2,← hre,hO 0 1,Matrix.mul_assoc,hsq,Matrix.mul_one]
    have hz := congrArg (fun X : RegisterMatrix n => (X * O 3).trace) hEq
    simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at hz
    have hz' : (O 1 * O 3).trace = 0 :=
      product_trace_different_labels_zero _ _ (fun he => (by decide : (1 : Fin 4) ≠ 3) (hu he))
    rw [hz'] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc0
  have h123 : l 1 2 3 = 0 := by
    have hre : O 0 * O 1 * O 1 = c • (O 2 * O 1) := by rw [hp, Matrix.smul_mul]
    have hEq : c • (O 1 * O 2) = O 0 := by
      rw [hO 1 2,← hre,Matrix.mul_assoc,hsq,Matrix.mul_one]
    have hz := congrArg (fun X : RegisterMatrix n => (X * O 3).trace) hEq
    simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at hz
    have hz' : (O 0 * O 3).trace = 0 :=
      product_trace_different_labels_zero _ _ (fun he => (by decide : (0 : Fin 4) ≠ 3) (hu he))
    rw [hz'] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc0
  have hrepeat₁ (i j : Fin 4) : l i i j = 0 := by unfold l; rw [hsq,Matrix.one_mul,htrace]
  have hrepeat₂ (i j : Fin 4) : l i j i = 0 := by rw [hperm₂, hrepeat₁]
  have hrepeat₃ (i j : Fin 4) : l i j j = 0 := by rw [hperm₁, hrepeat₂]
  have hn : 6 * (a 0 : ℂ) * (a 1 : ℂ) * (a 2 : ℂ) * ((2 : ℂ)^n * c) ≠ 0 := by
    have hu (i : Fin 4) : (a i : ℂ) ≠ 0 := by exact_mod_cast ha i
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hu 0)) (hu 1)) (hu 2))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0)
  let v (i : Fin 4) : ℂ := a i
  have hpoly := four_finset_cubic_polynomial l v ((2 : ℂ)^n * c) hperm₁ hperm₂
    hrepeat₁ hrepeat₂ hrepeat₃ h012 h013 h023 h123
  have hperm (i j k : Fin 4) : l k j i = l i j k := by
    rw [hperm₁ k j i, hperm₂ j k i, hperm₁ j i k]
  have he := trace_cubic_pauli_expansion v O
  change (((∑ i, v i • O i) * (∑ i, v i • O i)) * (∑ i, v i • O i)).trace =
    ∑ i, ∑ j, ∑ k, v i * (v j * (v k * l k j i)) at he
  simp_rw [hperm] at he
  have htotal := he.trans hpoly
  change (((∑ i, v i • O i) * (∑ i, v i • O i)) * (∑ i, v i • O i)).trace ≠ 0
  intro hz
  exact hn (htotal.symm.trans hz)

end PauliTomography

#print axioms PauliTomography.three_active_four_term_one_positive
#print axioms PauliTomography.cubic_trace_if_three_sum_zero
#print axioms PauliTomography.cubic_trace_of_rank_two_one_positive
