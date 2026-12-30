import PhysicalFourierReplacement
import RankFourOneNeighbour

open Matrix Unitary
open scoped ComplexOrder

namespace PauliTomography

private theorem identity_active_label : activePauliLabel 0 = (fun _ => 0) := by decide

private theorem identity_active_observable : pauliObservable (activePauliLabel 0) = 1 := by
  rw [identity_active_label]
  ext i j
  simp only [pauliObservable, Matrix.of_apply, singlePauli, ite_true, Matrix.one_apply]
  rw [Fintype.prod_ite_zero]
  simp only [← funext_iff, Finset.prod_const_one]

theorem trace_active_nonzero (x : ActiveFour) (hx : x ≠ 0) :
    (pauliObservable (activePauliLabel x)).trace = 0 := by
  have horth := pauliTraceOrthogonal 2 (activePauliLabel 0) (activePauliLabel x)
  rw [identity_active_observable, one_mul] at horth
  have hne : activePauliLabel 0 ≠ activePauliLabel x :=
    fun h => hx (activePauliLabel_bijective.1 h).symm
  rw [ite_eq_right hne] at horth
  exact horth

theorem positiveCount_of_traceless_scaled_involution (H : RegisterMatrix 2)
    (hH : H.IsHermitian) (hTrace : H.trace = 0) (s : ℝ) (hs : s ≠ 0)
    (hsq : H * H = ((s : ℂ) * s) • (1 : RegisterMatrix 2)) :
    positiveCount hH = 2 := by
  classical
  let C := conjStarAlgAut ℂ (RegisterMatrix 2) (star hH.eigenvectorUnitary)
  let eigs := hH.eigenvalues
  have hD : C H = diagonal (fun i => (eigs i : ℂ)) := hH.conjStarAlgAut_star_eigenvectorUnitary
  have hd := congrArg C hsq
  rw [map_mul, hD, map_smul, map_one, Matrix.diagonal_mul_diagonal] at hd
  have hsquare (i : QubitIndex 2) : eigs i * eigs i = s * s := by
    have hi := congrArg (fun A : RegisterMatrix 2 => A i i) hd
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, ← Complex.ofReal_mul] at hi
    exact Complex.ofReal_injective hi
  have hsign (i : QubitIndex 2) : eigs i = |s| ∨ eigs i = -|s| := by
    have ht : (eigs i - |s|) * (eigs i + |s|) = 0 := by
      rw [show (eigs i - |s|) * (eigs i + |s|) = eigs i * eigs i - |s| ^ 2 by ring,
        sq_abs, hsquare]
      ring
    exact (mul_eq_zero.mp ht).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  let T : Finset (QubitIndex 2) := Finset.univ.filter (fun i => 0 < eigs i)
  have habs : 0 < |s| := abs_pos.mpr hs
  have heigs (i : QubitIndex 2) : eigs i = if i ∈ T then |s| else -|s| := by
    rcases hsign i with hi | hi
    · simp [T, hi, habs]
    · simp [T, hi, habs.not_gt]
  have htr : (∑ i, eigs i) = 0 := by
    have he := hH.trace_eq_sum_eigenvalues
    change H.trace = _ at he
    rw [hTrace] at he
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    exact he.symm
  have hcard : Fintype.card (QubitIndex 2) = 4 := by decide
  have hsum : (∑ i, eigs i) = (2 * T.card - 4 : ℝ) * |s| := by
    simp_rw [heigs, show ∀ i : QubitIndex 2,
      (if i ∈ T then |s| else -|s|) = (if i ∈ T then 2 * |s| else 0) - |s| by
        intro i
        split <;> ring]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_univ, hcard]
    push_cast
    ring
  have he : (2 * T.card - 4 : ℝ) = 0 :=
    (mul_eq_zero.mp (hsum.symm.trans htr)).resolve_right habs.ne'
  have hT : T.card = 2 := by exact_mod_cast (show (T.card : ℝ) = 2 by linarith)
  unfold positiveCount
  simpa [T, eigs, Fintype.card_subtype] using hT

/-- A nonzero real multiple of a nonidentity active Pauli on two qubits
has two positive eigenvalues. -/
theorem positiveCount_active_pauli_multiple (x : ActiveFour) (hx : x ≠ 0)
    (s : ℝ) (hs : s ≠ 0)
    (hH : ((s : ℂ) • pauliObservable (activePauliLabel x)).IsHermitian) :
    positiveCount hH = 2 := by
  refine positiveCount_of_traceless_scaled_involution _ hH ?_ s hs ?_
  · rw [Matrix.trace_smul, trace_active_nonzero x hx, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, active_pauli_square]

/-- If a Hermitian active sum has at most one positive eigenvalue and all
Pauli coordinates except one nonidentity direction vanish, it is zero. -/
theorem active_sum_eq_zero_of_one_direction (K : RegisterMatrix 2)
    (hK : K.IsHermitian) (hpos : positiveCount hK ≤ 1)
    (α : ActiveFour) (hα : α ≠ 0)
    (hcoord : ∀ x ≠ α, (observableCoordinate K (activePauliLabel x)).re = 0) :
    K = 0 := by
  classical
  let p := activePauliLabel α
  have hcoeff (q : PauliLabel 2) (hq : q ≠ p) : observableCoordinate K q = 0 := by
    obtain ⟨x,rfl⟩ := activePauliLabel_bijective.2 q
    have hne : x ≠ α := fun h => hq (congrArg activePauliLabel h)
    rw [← observableCoordinate_ofReal hK, hcoord x hne, Complex.ofReal_zero]
  have hKexp := eq_sum_observableCoordinate (pauliTraceOrthogonal 2) K
  rw [Finset.sum_eq_single p] at hKexp
  · rw [← observableCoordinate_ofReal hK] at hKexp
    let s := (observableCoordinate K p).re
    by_cases hs : s = 0
    · simpa [s, hs] using hKexp
    · have hherm : ((s : ℂ) • pauliObservable (activePauliLabel α)).IsHermitian :=
        hKexp ▸ hK
      have hcount := positiveCount_active_pauli_multiple α hα s hs hherm
      have htransfer {A B : RegisterMatrix 2} (hAB : A = B)
          (hA : A.IsHermitian) (hB : B.IsHermitian) :
          positiveCount hA = positiveCount hB := by subst B; rfl
      have hcount' := (htransfer hKexp hK hherm).trans hcount
      omega
  · intro q _ hq
    simp [hcoeff q hq]
  · simp

private theorem psi_double_zero (w : CentralTwo) : w + w = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  funext i
  exact h (w i)

private theorem one_character (χ : CentralTwo) : centralCharacter 0 χ = 1 := by
  simp [centralCharacter]

/-- In the physical normal form, one complete nonidentity fibre and a
compatible frequency choice force exact cancellation of the aligned blocks. -/
theorem aligned_sum_eq_zero_of_unique_complete_fibre
    (z : ActiveFour →ₗ[ZMod 2] CentralTwo)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (P : RegisterMatrix 2)
    (hzero : physicalBlock 0 (activeCentralExpansion b) = P)
    (U A : NonzeroCentral → RegisterMatrix 2)
    (hUchar : ∀ χ x, U χ * pauliObservable (activePauliLabel x) * U χ =
      (centralCharacter (z x) χ : ℂ) • pauliObservable (activePauliLabel x))
    (hblocks : ∀ χ : NonzeroCentral, physicalBlock χ (activeCentralExpansion b) = -(U χ * A χ * U χ))
    (htr : (activeCentralExpansion b).trace = 0)
    (α : ActiveFour) (hα : α ≠ 0)
    (hmissing : ∀ x ≠ 0, x ≠ α → b (activePauliLabel x) (z x) = 0)
    (hK : (P - ∑ χ, A χ).IsHermitian)
    (hpos : positiveCount hK ≤ 1) :
    ∑ χ, A χ = P := by
  classical
  have hcoeff0 : b (activePauliLabel 0) 0 = 0 := by
    have hsum : (∑ χ, (physicalBlock χ (activeCentralExpansion b)).trace) =
        (activeCentralExpansion b).trace := by
      unfold Matrix.trace
      rw [← Equiv.sum_comp blockIndexEquiv]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have htrace (χ : CentralTwo) :
        (observableCoordinate (physicalBlock χ (activeCentralExpansion b)) (activePauliLabel 0)).re =
        (physicalBlock χ (activeCentralExpansion b)).trace.re / 4 := by
      unfold observableCoordinate
      rw [identity_active_observable, one_mul,
        show (2 : ℂ) ^ 2 = (↑(4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    have hre := congrArg Complex.re hsum
    rw [Complex.re_sum, htr, Complex.zero_re] at hre
    have hw := physicalBlock_walsh_recover b (activePauliLabel 0) 0
    simp_rw [htrace, one_character, one_mul] at hw
    rw [← Finset.sum_div, hre, zero_div] at hw
    linarith
  have hcoord (x : ActiveFour) (hx : x ≠ α) :
      (observableCoordinate (P - ∑ χ, A χ) (activePauliLabel x)).re = 0 := by
    have hb : b (activePauliLabel x) (z x) = 0 := by
      by_cases h0 : x = 0
      · subst x
        rw [map_zero]
        exact hcoeff0
      · exact hmissing x h0 hx
    have h := aligned_walsh_missing z b P hzero U A hblocks x (z x) (fun χ => hUchar χ x) hb
    simp only [psi_double_zero, one_character, one_mul] at h
    rw [← map_sum, ← map_sub] at h
    unfold observableCoordinate
    rw [show (2 : ℂ) ^ 2 = (↑(4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    change activeTracePairing x (P - ∑ χ, A χ) / 4 = 0
    rw [h, zero_div]
  exact (sub_eq_zero.mp (active_sum_eq_zero_of_one_direction _ hK hpos α hα hcoord)).symm

end PauliTomography

#print axioms PauliTomography.positiveCount_active_pauli_multiple
#print axioms PauliTomography.active_sum_eq_zero_of_one_direction
#print axioms PauliTomography.aligned_sum_eq_zero_of_unique_complete_fibre
