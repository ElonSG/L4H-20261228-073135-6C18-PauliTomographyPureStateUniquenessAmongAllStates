import PauliOmittedExpansion
import Mathlib.Algebra.BigOperators.Ring.Finset

open Matrix

namespace PauliTomography

private theorem singlePauli_trace_pair (p q : Fin 4) :
    (∑ i : Fin 2, ∑ j : Fin 2, singlePauli p i j * singlePauli q j i) =
      if p = q then 2 else 0 := by
  fin_cases p <;> fin_cases q <;>
    norm_num [Fin.sum_univ_two, singlePauli, Complex.I_mul_I]

/-- The tensor-product trace pairing for the frozen Pauli definition. -/
theorem pauliTraceOrthogonal (n : ℕ) : PauliTraceOrthogonal n := by
  classical
  intro p q
  change (∑ i : QubitIndex n, ∑ j : QubitIndex n,
    (∏ a, singlePauli (p a) (i a) (j a)) *
      ∏ a, singlePauli (q a) (j a) (i a)) = _
  simp only [← Finset.prod_mul_distrib]
  have hrow (i : QubitIndex n) := (Fintype.prod_sum (fun (a : Fin n) (j : Fin 2) =>
    singlePauli (p a) (i a) j * singlePauli (q a) j (i a))).symm
  simp_rw [hrow]
  have hcol := (Fintype.prod_sum (fun (a : Fin n) (i : Fin 2) =>
    ∑ j : Fin 2, singlePauli (p a) i j * singlePauli (q a) j i)).symm
  rw [hcol]
  simp_rw [singlePauli_trace_pair]
  rw [Fintype.prod_ite_zero]
  simp only [← funext_iff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exact real-coefficient expansion over omitted Pauli labels. -/
theorem measurementKernel_eq_sum_omitted {n : ℕ} {S : Set (PauliLabel n)}
    {H : RegisterMatrix n} (hH : InMeasurementKernel S H) :
    H = ∑ q ∈ omittedLabels S, ((observableCoordinate H q).re : ℂ) • pauliObservable q :=
  eq_sum_omitted_observables (pauliTraceOrthogonal n) S hH.1 hH.2.2

/-- A UDP/UDA separation yields a one-positive high-rank kernel matrix
expressed as a real linear combination of omitted Pauli observables. -/
theorem exists_omitted_kernel_of_udp_not_uda {n : ℕ} {S : Set (PauliLabel n)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) :
    ∃ (H : RegisterMatrix n) (hH : InMeasurementKernel S H),
      positiveCount hH.1 = 1 ∧ 2 < H.rank ∧
        H = ∑ q ∈ omittedLabels S, ((observableCoordinate H q).re : ℂ) • pauliObservable q :=
  exists_omitted_observable_obstruction (pauliTraceOrthogonal n) hUDP hbad

end PauliTomography

#print axioms PauliTomography.pauliTraceOrthogonal
#print axioms PauliTomography.measurementKernel_eq_sum_omitted
#print axioms PauliTomography.exists_omitted_kernel_of_udp_not_uda
