import RankSixCompleteFibreLimit

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

private theorem hermitian_idempotent_rank_eq_trace {n : ℕ} {A : RegisterMatrix n}
    (hA : A.IsHermitian) (hidem : A * A = A) : (A.rank : ℂ) = A.trace := by
  let e := hA.eigenvalues
  let U := star hA.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (RegisterMatrix n) U
  have hdiag : C A = Matrix.diagonal (fun i => (e i : ℂ)) :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have h : C A * C A = C A := by rw [← map_mul,hidem]
  rw [hdiag,Matrix.diagonal_mul_diagonal] at h
  have he (i : QubitIndex n) : e i = 0 ∨ e i = 1 := by
    have hh := congrArg (fun M : RegisterMatrix n => M i i) h
    simp only [Matrix.diagonal_apply_eq,← Complex.ofReal_mul] at hh
    have hreal := Complex.ofReal_injective hh
    exact (mul_eq_zero.mp (show e i * (e i - 1) = 0 by nlinarith)).imp id sub_eq_zero.mp
  rw [hA.rank_eq_card_non_zero_eigs, hA.trace_eq_sum_eigenvalues,Fintype.card_subtype]
  change ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℂ) = ∑ i, (e i : ℂ)
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases he i with hi | hi <;> simp [hi]

private theorem activePauli_commutes_of_pairing_zero {n : ℕ} (p q : PauliLabel n)
    (h : commutationPairing p q = 0) :
    pauliObservable p * pauliObservable q = pauliObservable q * pauliObservable p := by
  have hs : pauliProductSign p q = 1 := by
    rw [frozenBinaryPairing_sign,← commutationPairing_eq_binary,h]
    norm_num
  simpa [hs] using observable_swap p q

private theorem trace_active_zero_of_ne {n : ℕ} {p : PauliLabel n} (h : p ≠ 0) :
    (pauliObservable p).trace = 0 := by
  have hp := pauliTraceOrthogonal n (0 : PauliLabel n) p
  rw [show pauliObservable (0 : PauliLabel n) = 1 from pauliObservable_identity,
    Matrix.one_mul,ite_eq_right h.symm] at hp
  exact hp

private theorem activeQuartet_step_labels {p q r s : PauliLabel 3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : pauliLabelAdd (pauliLabelAdd p q) r = s) :
    pauliLabelAdd p (pauliLabelAdd p q) = q ∧
      pauliLabelAdd p (pauliLabelAdd p r) = r ∧
      pauliLabelAdd (pauliLabelAdd p q) (pauliLabelAdd p r) = pauliLabelAdd q r ∧
      pauliLabelAdd p (pauliLabelAdd q r) = s ∧
      pauliLabelAdd p q ≠ 0 ∧ pauliLabelAdd p r ≠ 0 ∧ pauliLabelAdd q r ≠ 0 := by
  have hb : ∀ p q r : Fin 4,
      pauliLetterAdd p (pauliLetterAdd p q) = q ∧
      pauliLetterAdd p (pauliLetterAdd p r) = r ∧
      pauliLetterAdd (pauliLetterAdd p q) (pauliLetterAdd p r) = pauliLetterAdd q r ∧
      pauliLetterAdd p (pauliLetterAdd q r) = pauliLetterAdd (pauliLetterAdd p q) r ∧
      (pauliLetterAdd p q = 0 → p = q) := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · funext i; exact (hb (p i) (q i) (r i)).1
  · funext i; exact (hb (p i) (q i) (r i)).2.1
  · funext i; exact (hb (p i) (q i) (r i)).2.2.1
  · rw [← h]
    funext i
    exact (hb (p i) (q i) (r i)).2.2.2.1
  · intro he
    apply hpq
    exact funext fun i => (hb (p i) (q i) (r i)).2.2.2.2 (congrFun he i)
  · intro he
    apply hpr
    exact funext fun i => (hb (p i) (r i) (q i)).2.2.2.2 (congrFun he i)
  · intro he
    apply hqr
    exact funext fun i => (hb (q i) (r i) (p i)).2.2.2.2 (congrFun he i)

private theorem labels_commute_with_sums {p q r : PauliLabel 3}
    (hpq : commutationPairing p q = 0) (hpr : commutationPairing p r = 0)
    (hqr : commutationPairing q r = 0) :
    commutationPairing p (pauliLabelAdd p q) = 0 ∧
      commutationPairing p (pauliLabelAdd p r) = 0 ∧
      commutationPairing (pauliLabelAdd p q) (pauliLabelAdd p r) = 0 := by
  simp only [commutationPairing_eq_binary] at hpq hpr hqr ⊢
  simp only [frozenBinaryEquiv_add,frozenBinaryPairing_add_left,frozenBinaryPairing_add_right,
    frozenBinaryPairing_diag,hpq,hpr,hqr,zero_add]
  rw [frozenBinaryPairing_symm (frozenBinaryEquiv 3 q) (frozenBinaryEquiv 3 p),hpq]
  simp

/-- A commuting affine quartet of nonidentity three-qubit Paulis supports
an explicit Hermitian traceless rank-two linear combination. -/
theorem three_active_rank_two_from_commuting_quartet {p q r s : PauliLabel 3}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hc₁ : commutationPairing p q = 0) (hc₂ : commutationPairing p r = 0) (hc₃ : commutationPairing q r = 0)
    (hsum : pauliLabelAdd (pauliLabelAdd p q) r = s) :
    ∃ (A : RegisterMatrix 3) (a b c d : ℂ), A.IsHermitian ∧ A.trace = 0 ∧ A.rank = 2 ∧
      A = a • pauliObservable p + b • pauliObservable q + c • pauliObservable r + d • pauliObservable s := by
  classical
  let P := pauliObservable p
  let B := pauliObservable (pauliLabelAdd p q)
  let C := pauliObservable (pauliLabelAdd p r)
  let K := (1 / 4 : ℂ) • ((1 + B) * (1 + C))
  obtain ⟨hq',hr',hs',hs'',hB0,hC0,hBC0⟩ := activeQuartet_step_labels hpq hpr hqr hsum
  obtain ⟨hPB,hPC,hBC⟩ := labels_commute_with_sums hc₁ hc₂ hc₃
  have hcBC : Commute B C := activePauli_commutes_of_pairing_zero _ _ hBC
  have hcPB : Commute P B := activePauli_commutes_of_pairing_zero _ _ hPB
  have hcPC : Commute P C := activePauli_commutes_of_pairing_zero _ _ hPC
  have hB : B.IsHermitian := observable_isHermitian _
  have hC : C.IsHermitian := observable_isHermitian _
  have hk : Commute (1 + B) (1 + C) :=
    (Commute.one_right (1+B)).add_right ((Commute.one_left C).add_left hcBC)
  have hK : K.IsHermitian := by
    change Kᴴ = K
    simp only [K,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,hB.eq,hC.eq]
    norm_num
    rw [hk.eq]
  have hsq (D : RegisterMatrix 3) (hD : D * D = 1) : (1+D)*(1+D) = (2 : ℂ) • (1+D) := by
    simp only [add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,hD]
    module
  have hK2 : K*K = K := by
    have hprod : ((1+B)*(1+C))*((1+B)*(1+C)) = ((1+B)*(1+B))*((1+C)*(1+C)) := by
      simpa only [pow_two] using hk.mul_pow 2
    unfold K
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hprod,
      hsq B (frozen_observable_square _), hsq C (frozen_observable_square _),
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
    norm_num
  have hBCterm : B*C = pauliProductPhase (pauliLabelAdd p q) (pauliLabelAdd p r) •
      pauliObservable (pauliLabelAdd q r) := by
    unfold B C
    rw [observable_product,hs']
  have htraceK : K.trace = 2 := by
    have htrBC : (B*C).trace = 0 := by rw [hBCterm,Matrix.trace_smul,trace_active_zero_of_ne hBC0,smul_zero]
    unfold K
    rw [Matrix.trace_smul, add_mul, Matrix.one_mul,mul_add,Matrix.mul_one,
      Matrix.trace_add,Matrix.trace_add,Matrix.trace_add, Matrix.trace_one]
    change (1 / 4 : ℂ) • ((Fintype.card (QubitIndex 3) : ℂ) + C.trace + (B.trace + (B * C).trace)) = 2
    rw [show C.trace = 0 from trace_active_zero_of_ne hC0,show B.trace = 0 from trace_active_zero_of_ne hB0,htrBC]
    norm_num [QubitIndex,Fintype.card_fun]
  have hKr : K.rank = 2 := by exact_mod_cast ((hermitian_idempotent_rank_eq_trace hK hK2).trans htraceK)
  let A := P*K
  have hPK : Commute P K := by
    unfold K
    apply Commute.smul_right
    exact ((Commute.one_right P).add_right hcPB).mul_right ((Commute.one_right P).add_right hcPC)
  have hAH : A.IsHermitian := by
    change (P*K)ᴴ = P*K
    have hP : P.IsHermitian := observable_isHermitian _
    rw [Matrix.conjTranspose_mul,hP.eq,hK.eq,hPK.eq]
  have hAr : A.rank = 2 := by
    have hP2 : P*P = 1 := frozen_observable_square _
    have hUnit : IsUnit P := ⟨⟨P,P,hP2,hP2⟩,rfl⟩
    unfold A
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),hKr]
  let a : ℂ := 1/4
  let b := a * pauliProductPhase p (pauliLabelAdd p q)
  let c := a * pauliProductPhase p (pauliLabelAdd p r)
  let d := a * pauliProductPhase (pauliLabelAdd p q) (pauliLabelAdd p r) * pauliProductPhase p (pauliLabelAdd q r)
  have he : A = a • pauliObservable p + b • pauliObservable q + c • pauliObservable r + d • pauliObservable s := by
    unfold A K
    have hdet : P * ((1+B)*(1+C)) = P + P*B + P*C + P*(B*C) := by
      simp only [add_mul,mul_add,Matrix.one_mul,Matrix.mul_one]
      abel
    rw [Matrix.mul_smul,hdet,hBCterm,Matrix.mul_smul]
    unfold P B C
    rw [observable_product,observable_product,observable_product,hq',hr',hs'']
    simp only [smul_add,smul_smul,a,b,c,d,mul_assoc]
  have hAtr : A.trace = 0 := by
    rw [he]
    simp only [Matrix.trace_add,Matrix.trace_smul,trace_active_zero_of_ne hp,trace_active_zero_of_ne hq,
      trace_active_zero_of_ne hr,trace_active_zero_of_ne hs,smul_zero,add_zero]
  exact ⟨A,a,b,c,d,hAH,hAtr,hAr,he⟩

end PauliTomography

#print axioms PauliTomography.three_active_rank_two_from_commuting_quartet
