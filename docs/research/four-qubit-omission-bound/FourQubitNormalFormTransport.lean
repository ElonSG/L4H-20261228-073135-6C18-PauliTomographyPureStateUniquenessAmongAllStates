import FourQubitNormalForm
import PauliMeasurementTransport

open Matrix Unitary

namespace PauliTomography

/-- A signed unitary equivalence of the full frozen measurement family
transports the active-central conclusion back to the original protocol. -/
theorem pauliUDA_of_udp_transported_central_normal_form {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S)
    (U : unitary (RegisterMatrix 4)) (e : PauliLabel 4 ≃ PauliLabel 4)
    (s : PauliLabel 4 → ℂ) (hs : ∀ p, s p ≠ 0)
    (hU : ∀ p, conjStarAlgAut ℂ (RegisterMatrix 4) U (pauliObservable p) =
      s p • pauliObservable (e p))
    (hform : ∀ q ∉ e '' S, ∃ c, physicalFibreLabel c = q)
    (hNo : ¬ThreeFibrePairs (physicalOmittedFibres (e '' S)))
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres (e '' S))) = ⊤) :
    pauliUDA S := by
  classical
  have hu := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hgood := pauliUDA_of_udp_central_normal_form hu hform hNo hspan
  by_contra hbad
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let C := conjStarAlgAut ℂ (RegisterMatrix 4) U
  have hk : InMeasurementKernel (e '' S) (C H) :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hp : positiveCount hk.1 = 1 :=
    (positiveCount_unitary_register U H hH.1 hk.1).trans hpos
  have hn : C H ≠ 0 := by
    intro h
    have hzero := hk.1.eigenvalues_eq_zero_iff.mpr h
    have hempty : positiveCount hk.1 = 0 := by
      unfold positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hzero i.val, Pi.zero_apply, lt_self_iff_false]
        using i.property : False)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia (e '' S)).mp hgood _ hk hn).1
  omega

end PauliTomography

#print axioms PauliTomography.pauliUDA_of_udp_transported_central_normal_form
