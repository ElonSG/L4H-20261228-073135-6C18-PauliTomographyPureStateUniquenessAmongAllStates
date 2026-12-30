import Target
import KernelSpectrum

open Matrix
open scoped ComplexOrder

namespace PauliTomography

/-- A traceless Hermitian change invisible to every retained measurement.
Unit-trace normalization supplies the trace constraint even when the identity
observable is omitted. -/
def InMeasurementKernel {n : ℕ} (S : Set (PauliLabel n)) (H : RegisterMatrix n) : Prop :=
  H.IsHermitian ∧ H.trace = 0 ∧ ∀ p ∈ S, (pauliObservable p * H).trace = 0

private theorem measurement_identity {n : ℕ} :
    pauliObservable (fun _ : Fin n => (0 : Fin 4)) = (1 : RegisterMatrix n) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [pauliObservable, singlePauli]
  · obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! h
      exact hij (funext h)
    rw [Matrix.one_apply_ne hij]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [singlePauli, hk])

/-- If the identity is measured, tracelessness already follows from vanishing data. -/
theorem kernel_iff_vanishing_data {n : ℕ} {S : Set (PauliLabel n)}
    (hI : (fun _ => 0) ∈ S) {H : RegisterMatrix n} :
    InMeasurementKernel S H ↔ H.IsHermitian ∧ ∀ p ∈ S, (pauliObservable p * H).trace = 0 := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hh, hdata⟩ => ⟨hh, ?_, hdata⟩⟩
  simpa only [measurement_identity, one_mul] using hdata _ hI

theorem state_sub_mem_kernel {n : ℕ} {S : Set (PauliLabel n)} {ρ σ : RegisterMatrix n}
    (hρ : registerState ρ) (hσ : registerState σ) (hdata : equalPauliData S ρ σ) :
    InMeasurementKernel S (ρ - σ) := by
  refine ⟨hρ.1.isHermitian.sub hσ.1.isHermitian, ?_, ?_⟩
  · rw [trace_sub, hρ.2, hσ.2, sub_self]
  · intro p hp
    rw [mul_sub, trace_sub, hdata p hp, sub_self]

/-- Turn any nonzero kernel element into two distinct indistinguishable states,
with ranks determined by the positive and negative eigenvalue counts. -/
theorem exists_equal_data_of_kernel {n : ℕ} {S : Set (PauliLabel n)} {H : RegisterMatrix n}
    (hH : InMeasurementKernel S H) (hne : H ≠ 0) :
    ∃ ρ σ : RegisterMatrix n, ∃ t : ℝ, 0 < t ∧
      registerState ρ ∧ registerState σ ∧ ρ ≠ σ ∧ equalPauliData S ρ σ ∧
      ρ.rank = positiveCount hH.1 ∧ σ.rank = negativeCount hH.1 ∧
      H = (t : ℂ) • (ρ - σ) := by
  obtain ⟨ρ, σ, t, ht, hρpsd, hσpsd, hρtr, hσtr, hρrk, hσrk, hsplit⟩ :=
    exists_normalized_spectral_parts hH.1 hH.2.1 hne
  refine ⟨ρ, σ, t, ht, ⟨hρpsd, hρtr⟩, ⟨hσpsd, hσtr⟩, ?_, ?_, hρrk, hσrk, hsplit⟩
  · intro he
    exact hne (by simp [hsplit, he])
  · intro p hp
    have h := hH.2.2 p hp
    rw [hsplit, Matrix.mul_smul, trace_smul, mul_sub, trace_sub, smul_eq_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast ht.ne'))

/-- Universal pure versus pure uniqueness is equivalent to excluding rank-two
elements from the traceless Hermitian kernel. -/
theorem pauliUDP_iff_no_rank_two {n : ℕ} (S : Set (PauliLabel n)) :
    pauliUDP S ↔ ∀ H : RegisterMatrix n, InMeasurementKernel S H → H.rank ≠ 2 := by
  constructor
  · intro hUDP H hH htwo
    have hne : H ≠ 0 := by
      intro h
      rw [h, rank_zero] at htwo
      omega
    obtain ⟨hp, hn⟩ := positive_negative_counts_pos hH.1 hH.2.1 hne
    have hsum := rank_eq_positiveCount_add_negativeCount hH.1
    obtain ⟨ρ, σ, _, _, hρ, hσ, hdistinct, hdata, hρrk, hσrk, _⟩ :=
      exists_equal_data_of_kernel hH hne
    exact hdistinct (hUDP ρ σ ⟨hρ, by omega⟩ ⟨hσ, by omega⟩ hdata)
  · intro hkernel ρ σ hρ hσ hdata
    by_contra hd
    have hne : ρ - σ ≠ 0 := sub_ne_zero.mpr hd
    have hH := state_sub_mem_kernel hρ.1 hσ.1 hdata
    obtain ⟨hp, hn⟩ := positive_negative_counts_pos hH.1 hH.2.1 hne
    obtain ⟨hp', hn'⟩ := inertia_le_ranks_of_sub hρ.1.1 hσ.1.1
    have hsum := rank_eq_positiveCount_add_negativeCount hH.1
    have hρrk : ρ.rank = 1 := hρ.2
    have hσrk : σ.rank = 1 := hσ.2
    change positiveCount hH.1 ≤ ρ.rank at hp'
    change negativeCount hH.1 ≤ σ.rank at hn'
    exact hkernel _ hH (by omega)

/-- Universal pure versus arbitrary-state uniqueness is equivalent to requiring
at least two eigenvalues of each sign for every nonzero kernel element. -/
theorem pauliUDA_iff_inertia {n : ℕ} (S : Set (PauliLabel n)) :
    pauliUDA S ↔ ∀ (H : RegisterMatrix n) (hH : InMeasurementKernel S H), H ≠ 0 →
      2 ≤ positiveCount hH.1 ∧ 2 ≤ negativeCount hH.1 := by
  constructor
  · intro hUDA H hH hne
    obtain ⟨hp, hn⟩ := positive_negative_counts_pos hH.1 hH.2.1 hne
    obtain ⟨ρ, σ, _, _, hρ, hσ, hdistinct, hdata, hρrk, hσrk, _⟩ :=
      exists_equal_data_of_kernel hH hne
    constructor
    · by_contra hsmall
      exact hdistinct (hUDA ρ σ ⟨hρ, by omega⟩ hσ hdata)
    · by_contra hsmall
      exact hdistinct ((hUDA σ ρ ⟨hσ, by omega⟩ hρ
        (fun p hp => (hdata p hp).symm)).symm)
  · intro hkernel ρ σ hρ hσ hdata
    by_contra hd
    have hne : ρ - σ ≠ 0 := sub_ne_zero.mpr hd
    have hH := state_sub_mem_kernel hρ.1 hσ hdata
    have h₂ := (hkernel _ hH hne).1
    have h₁ := (inertia_le_ranks_of_sub hρ.1.1 hσ.1).1
    have hρrk : ρ.rank = 1 := hρ.2
    change positiveCount hH.1 ≤ ρ.rank at h₁
    omega

/-- The unresolved implication reduces exactly to finding a rank-two kernel
element whenever the same kernel contains a one-sided inertia obstruction. -/
theorem pauliUDP_implies_pauliUDA_iff {n : ℕ} (S : Set (PauliLabel n)) :
    (pauliUDP S → pauliUDA S) ↔
      ∀ (H : RegisterMatrix n) (hH : InMeasurementKernel S H),
        (positiveCount hH.1 = 1 ∨ negativeCount hH.1 = 1) →
        ∃ G : RegisterMatrix n, InMeasurementKernel S G ∧ G.rank = 2 := by
  classical
  constructor
  · intro himp H hH hsign
    by_contra hnone
    have hUDP : pauliUDP S := (pauliUDP_iff_no_rank_two S).mpr
      fun G hG hr => hnone ⟨G, hG, hr⟩
    have hne : H ≠ 0 := by
      intro he
      have hr := rank_eq_positiveCount_add_negativeCount hH.1
      have hr0 : H.rank = 0 := by rw [he, rank_zero]
      rcases hsign with hp | hn <;> omega
    obtain ⟨hp, hn⟩ := (pauliUDA_iff_inertia S).mp (himp hUDP) H hH hne
    rcases hsign with hh | hh <;> omega
  · intro hfind hUDP
    apply (pauliUDA_iff_inertia S).mpr
    intro H hH hne
    obtain ⟨hp, hn⟩ := positive_negative_counts_pos hH.1 hH.2.1 hne
    by_contra hs
    have hh : positiveCount hH.1 = 1 ∨ negativeCount hH.1 = 1 := by omega
    obtain ⟨G, hG, hGr⟩ := hfind H hH hh
    exact (pauliUDP_iff_no_rank_two S).mp hUDP G hG hGr

/-- A separation of UDP from UDA yields a kernel witness with the orientation
and rank bound used by the Pauli support estimates. -/
theorem exists_one_positive_kernel_of_udp_not_uda {n : ℕ} {S : Set (PauliLabel n)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) :
    ∃ (H : RegisterMatrix n) (hH : InMeasurementKernel S H),
      positiveCount hH.1 = 1 ∧ 2 < H.rank := by
  classical
  by_contra hnone
  apply hbad
  intro ρ σ hρ hσ hdata
  by_contra hne
  have hH := state_sub_mem_kernel hρ.1 hσ hdata
  obtain ⟨hpos, hneg⟩ := positive_negative_counts_pos hH.1 hH.2.1 (sub_ne_zero.mpr hne)
  have hpos' := (inertia_le_ranks_of_sub hρ.1.1 hσ.1).1
  change positiveCount hH.1 ≤ ρ.rank at hpos'
  have hρrk : ρ.rank = 1 := hρ.2
  have hsum := rank_eq_positiveCount_add_negativeCount hH.1
  have hntwo := (pauliUDP_iff_no_rank_two S).mp hUDP (ρ - σ) hH
  exact hnone ⟨ρ - σ, hH, by omega, by omega⟩

/-- Exact formulation of the frozen target as a reduction within each
measurement kernel. -/
theorem wishpool_target_iff_kernel_reduction :
    wishpool_target_prop ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ S : Set (PauliLabel n), (fun _ => 0) ∈ S →
        ∀ (H : RegisterMatrix n) (hH : InMeasurementKernel S H),
          (positiveCount hH.1 = 1 ∨ negativeCount hH.1 = 1) →
          ∃ G : RegisterMatrix n, InMeasurementKernel S G ∧ G.rank = 2 := by
  constructor
  · intro h n hn S hI
    exact (pauliUDP_implies_pauliUDA_iff S).mp (h n hn S hI)
  · intro h n hn S hI
    exact (pauliUDP_implies_pauliUDA_iff S).mpr (h n hn S hI)

end PauliTomography

#print axioms PauliTomography.exists_equal_data_of_kernel
#print axioms PauliTomography.kernel_iff_vanishing_data
#print axioms PauliTomography.pauliUDP_iff_no_rank_two
#print axioms PauliTomography.pauliUDA_iff_inertia
#print axioms PauliTomography.pauliUDP_implies_pauliUDA_iff
#print axioms PauliTomography.exists_one_positive_kernel_of_udp_not_uda
#print axioms PauliTomography.wishpool_target_iff_kernel_reduction
