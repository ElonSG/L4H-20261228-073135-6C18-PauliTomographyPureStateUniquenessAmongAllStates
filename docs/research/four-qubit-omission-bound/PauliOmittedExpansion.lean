import PauliKernelCriteria
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

open Matrix
open scoped ComplexOrder

namespace PauliTomography

private theorem singlePauli_conj (p : Fin 4) (i j : Fin 2) :
    star (singlePauli p j i) = singlePauli p i j := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    simp [singlePauli]

/-- The Pauli observables in the frozen target are Hermitian. -/
theorem observable_isHermitian {n : ℕ} (p : PauliLabel n) :
    (pauliObservable p).IsHermitian := by
  change (pauliObservable p)ᴴ = pauliObservable p
  ext i j
  simp only [conjTranspose_apply, pauliObservable, Matrix.of_apply, star_prod, singlePauli_conj]

/-- The trace pairing of two Hermitian matrices is real. -/
private theorem trace_mul_im_eq_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A * B).trace = (A * B).trace
  rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]

/-- The checked trace interface of the frozen tensor Pauli observables. -/
def PauliTraceOrthogonal (n : ℕ) : Prop :=
  ∀ (p q : PauliLabel n), (pauliObservable p * pauliObservable q).trace =
    if p = q then (2 : ℂ) ^ n else 0

/-- The complex coordinate of a matrix in the Pauli basis. -/
noncomputable def observableCoordinate {n : ℕ} (H : RegisterMatrix n) (q : PauliLabel n) : ℂ :=
  (pauliObservable q * H).trace / (2 : ℂ) ^ n

private theorem trace_pairing_sum {n : ℕ} (horth : PauliTraceOrthogonal n)
    (a : PauliLabel n → ℂ) (q : PauliLabel n) :
    (pauliObservable q * (∑ p, a p • pauliObservable p)).trace = a q * (2 : ℂ) ^ n := by
  classical
  simp only [Finset.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  unfold PauliTraceOrthogonal at horth
  simp_rw [horth]
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

private theorem observable_linearIndependent {n : ℕ} (horth : PauliTraceOrthogonal n) :
    LinearIndependent ℂ (pauliObservable : PauliLabel n → RegisterMatrix n) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha q
  have hz : (pauliObservable q * (∑ p, a p • pauliObservable p)).trace = 0 := by
    rw [ha, mul_zero, trace_zero]
  rw [trace_pairing_sum horth] at hz
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (by norm_num))

/-- Orthogonality and the matching dimension give the full coordinate expansion. -/
theorem eq_sum_observableCoordinate {n : ℕ} (horth : PauliTraceOrthogonal n)
    (H : RegisterMatrix n) : H = ∑ q, observableCoordinate H q • pauliObservable q := by
  classical
  have hcard : Fintype.card (PauliLabel n) = Module.finrank ℂ (RegisterMatrix n) := by
    rw [Module.finrank_matrix]
    simp only [Fintype.card_fun, Fintype.card_fin, Module.finrank_self, mul_one, ← mul_pow]
    norm_num
  let B : Module.Basis (PauliLabel n) ℂ (RegisterMatrix n) :=
    basisOfLinearIndependentOfCardEqFinrank' pauliObservable (observable_linearIndependent horth) hcard
  have hB : (B : PauliLabel n → RegisterMatrix n) = pauliObservable :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hsum : (∑ q, B.repr H q • pauliObservable q) = H := by
    simpa only [← hB] using B.sum_repr H
  have hcoeff (q : PauliLabel n) : observableCoordinate H q = B.repr H q := by
    unfold observableCoordinate
    conv_lhs => rw [← hsum, trace_pairing_sum horth]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))
  simp_rw [hcoeff, hsum]

/-- Hermiticity makes each coordinate of the Pauli expansion real. -/
theorem observableCoordinate_ofReal {n : ℕ} {H : RegisterMatrix n} (hH : H.IsHermitian)
    (q : PauliLabel n) :
    ((observableCoordinate H q).re : ℂ) = observableCoordinate H q := by
  have him := trace_mul_im_eq_zero (observable_isHermitian q) hH
  apply Complex.ext
  · simp
  · unfold observableCoordinate
    have hd : (2 : ℂ) ^ n = Complex.ofReal ((2 : ℝ) ^ n) := by norm_cast
    rw [Complex.ofReal_im, hd, Complex.div_ofReal_im, him, zero_div]

/-- The labels absent from the retained measurement set. -/
noncomputable def omittedLabels {n : ℕ} (S : Set (PauliLabel n)) : Finset (PauliLabel n) := by
  classical
  exact Finset.univ.filter (fun q => q ∉ S)

@[simp] theorem mem_omittedLabels {n : ℕ} {S : Set (PauliLabel n)} {q : PauliLabel n} :
    q ∈ omittedLabels S ↔ q ∉ S := by
  classical
  simp [omittedLabels]

/-- A Hermitian matrix invisible on retained observables has its full real
Pauli expansion on the omitted observables. -/
theorem eq_sum_omitted_observables {n : ℕ} (horth : PauliTraceOrthogonal n)
    (S : Set (PauliLabel n)) {H : RegisterMatrix n} (hH : H.IsHermitian)
    (hdata : ∀ q ∈ S, (pauliObservable q * H).trace = 0) :
    H = ∑ q ∈ omittedLabels S,
      ((observableCoordinate H q).re : ℂ) • pauliObservable q := by
  classical
  simp_rw [observableCoordinate_ofReal hH]
  rw [omittedLabels, Finset.sum_filter]
  conv_lhs => rw [eq_sum_observableCoordinate horth H]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q ∈ S
  · simp [hq, observableCoordinate, hdata q hq]
  · simp [hq]

/-- A UDP/UDA gap supplies a trace-zero, one-positive, rank-at-least-three
matrix whose real expansion uses only omitted Pauli observables. -/
theorem exists_omitted_observable_obstruction {n : ℕ} (horth : PauliTraceOrthogonal n)
    {S : Set (PauliLabel n)} (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) :
    ∃ (H : RegisterMatrix n) (hH : InMeasurementKernel S H),
      positiveCount hH.1 = 1 ∧ 2 < H.rank ∧
        H = ∑ q ∈ omittedLabels S,
          ((observableCoordinate H q).re : ℂ) • pauliObservable q := by
  obtain ⟨H, hH, hp, hr⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  exact ⟨H, hH, hp, hr, eq_sum_omitted_observables horth S hH.1 hH.2.2⟩

end PauliTomography

#print axioms PauliTomography.observable_isHermitian
#print axioms PauliTomography.eq_sum_observableCoordinate
#print axioms PauliTomography.observableCoordinate_ofReal
#print axioms PauliTomography.eq_sum_omitted_observables
#print axioms PauliTomography.exists_omitted_observable_obstruction
