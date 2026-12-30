import PauliOmittedKernel

open Matrix Unitary
open scoped ComplexOrder

namespace PauliTomography

private theorem unitary_register_trace {n : ℕ} (U : unitary (RegisterMatrix n))
    (H : RegisterMatrix n) :
    (conjStarAlgAut ℂ (RegisterMatrix n) U H).trace = H.trace := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem unitary_register_rank {n : ℕ} (U : unitary (RegisterMatrix n))
    (H : RegisterMatrix n) :
    (conjStarAlgAut ℂ (RegisterMatrix n) U H).rank = H.rank := by
  rw [conjStarAlgAut_apply, ← Unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star]

private theorem unitary_register_hermitian {n : ℕ} (U : unitary (RegisterMatrix n))
    (H : RegisterMatrix n) :
    (conjStarAlgAut ℂ (RegisterMatrix n) U H).IsHermitian ↔ H.IsHermitian := by
  let C := conjStarAlgAut ℂ (RegisterMatrix n) U
  change star (C H) = C H ↔ star H = H
  rw [← map_star]
  exact ⟨fun h => C.injective h, congrArg C⟩

/-- A genuine signed unitary permutation of the frozen observables
preserves the measurement kernel on the image of the retained set. -/
theorem inMeasurementKernel_signed_unitary_iff {n : ℕ}
    (U : unitary (RegisterMatrix n)) (e : PauliLabel n ≃ PauliLabel n)
    (s : PauliLabel n → ℂ) (hs : ∀ p, s p ≠ 0)
    (hU : ∀ p, conjStarAlgAut ℂ (RegisterMatrix n) U (pauliObservable p) =
      s p • pauliObservable (e p))
    (S : Set (PauliLabel n)) (H : RegisterMatrix n) :
    InMeasurementKernel (e '' S) (conjStarAlgAut ℂ (RegisterMatrix n) U H) ↔
      InMeasurementKernel S H := by
  let C := conjStarAlgAut ℂ (RegisterMatrix n) U
  have hdata (p : PauliLabel n) :
      (pauliObservable p * H).trace = s p * (pauliObservable (e p) * C H).trace := by
    rw [← unitary_register_trace U (pauliObservable p * H), map_mul, hU,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  unfold InMeasurementKernel
  rw [unitary_register_hermitian, unitary_register_trace]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨fun h p hp => ?_, fun h q hq => ?_⟩))
  · rw [hdata, h (e p) ⟨p,hp,rfl⟩, mul_zero]
  · obtain ⟨p,hp,rfl⟩ := hq
    have he : s p * (pauliObservable (e p) * C H).trace = 0 := (hdata p).symm.trans (h p hp)
    exact (mul_eq_zero.mp he).resolve_left (hs p)

/-- The unitary permutation preserves universal pure-state uniqueness. -/
theorem pauliUDP_signed_unitary_iff {n : ℕ}
    (U : unitary (RegisterMatrix n)) (e : PauliLabel n ≃ PauliLabel n)
    (s : PauliLabel n → ℂ) (hs : ∀ p, s p ≠ 0)
    (hU : ∀ p, conjStarAlgAut ℂ (RegisterMatrix n) U (pauliObservable p) =
      s p • pauliObservable (e p))
    (S : Set (PauliLabel n)) : pauliUDP (e '' S) ↔ pauliUDP S := by
  let C := conjStarAlgAut ℂ (RegisterMatrix n) U
  rw [pauliUDP_iff_no_rank_two, pauliUDP_iff_no_rank_two]
  constructor
  · intro h H hH
    have hk := (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
    exact (unitary_register_rank U H) ▸ (h (C H) hk)
  · intro h K hK
    obtain ⟨H,rfl⟩ := C.surjective K
    have hk := (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mp hK
    change (conjStarAlgAut ℂ (RegisterMatrix n) U H).rank ≠ 2
    rw [unitary_register_rank]
    exact h H hk

/-- Positive inertia, including the multiplicity of a positive eigenvalue,
is invariant under the actual unitary conjugation. -/
theorem positiveCount_unitary_register {n : ℕ}
    (U : unitary (RegisterMatrix n)) (H : RegisterMatrix n)
    (hH : H.IsHermitian) (hC : (conjStarAlgAut ℂ (RegisterMatrix n) U H).IsHermitian) :
    positiveCount hC = positiveCount hH := by
  classical
  let C := conjStarAlgAut ℂ (RegisterMatrix n) U
  have hpoly : (C H).charpoly = H.charpoly := by
    unfold C
    rw [conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hr := congrArg Polynomial.roots hpoly
  change (conjStarAlgAut ℂ (RegisterMatrix n) U H).charpoly.roots = H.charpoly.roots at hr
  rw [hC.roots_charpoly_eq_eigenvalues, hH.roots_charpoly_eq_eigenvalues] at hr
  let f (x : ℂ) : Prop := 0 < x.re
  have hc := congrArg (fun m : Multiset ℂ => (m.filter f).card) hr
  rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map] at hc
  unfold positiveCount
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change (Multiset.filter (fun i => 0 < hC.eigenvalues i) Finset.univ.val).card =
    (Multiset.filter (fun i => 0 < hH.eigenvalues i) Finset.univ.val).card
  convert hc using 2
  all_goals rfl

end PauliTomography

#print axioms PauliTomography.inMeasurementKernel_signed_unitary_iff
#print axioms PauliTomography.pauliUDP_signed_unitary_iff
#print axioms PauliTomography.positiveCount_unitary_register
