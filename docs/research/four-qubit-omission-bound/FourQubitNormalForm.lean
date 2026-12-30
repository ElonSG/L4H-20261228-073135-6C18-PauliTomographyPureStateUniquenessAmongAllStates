import CompleteFibreGeometry
import IncompleteFibreObstruction

open Matrix Finset
open scoped ComplexOrder

namespace PauliTomography

/-- The four-qubit Pauli labels in the fixed two-active, two-central
computational normal form. -/
def physicalFibreLabel (c : FibreLabel) : PauliLabel 4 :=
  activeCentralLabel (activePauliLabel c.1) c.2

theorem physicalFibreLabel_injective : Function.Injective physicalFibreLabel := by
  intro a b h
  have hab : activePauliLabel a.1 = activePauliLabel b.1 := by
    funext i
    have hi := congrFun h (Fin.castAdd 2 i)
    simpa only [physicalFibreLabel, activeCentralLabel, Fin.append_left] using hi
  have hcent : a.2 = b.2 := by
    funext i
    have hi := congrFun h (Fin.natAdd 2 i)
    simp only [physicalFibreLabel, activeCentralLabel, Fin.append_right] at hi
    have hlocal : Function.Injective (fun v : ZMod 2 => if v = 0 then (0 : Fin 4) else 3) := by decide
    exact hlocal hi
  exact Prod.ext (activePauliLabel_bijective.1 hab) hcent

/-- Omitted labels restricted to the fixed central I/Z normal form. -/
def physicalOmittedFibres (S : Set (PauliLabel 4)) : Set FibreLabel :=
  {x | physicalFibreLabel x ∉ S}

/-- If every omitted frozen label lies in the fixed normal form, any
measurement-kernel matrix is the corresponding physical Walsh expansion. -/
theorem exists_normal_form_expansion {S : Set (PauliLabel 4)} {H : RegisterMatrix 4}
    (hH : InMeasurementKernel S H)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q) :
    ∃ b : PauliLabel 2 → CentralTwo → ℝ, H = activeCentralExpansion b ∧
      ∀ x w, (x,w) ∉ physicalOmittedFibres S → b (activePauliLabel x) w = 0 := by
  classical
  let b (p : PauliLabel 2) (w : CentralTwo) :=
    (observableCoordinate H (activeCentralLabel p w)).re
  have hb (x : ActiveFour) (w : CentralTwo) (hm : (x,w) ∉ physicalOmittedFibres S) :
      b (activePauliLabel x) w = 0 := by
    have hq : activeCentralLabel (activePauliLabel x) w ∈ S := not_not.mp hm
    unfold b observableCoordinate
    rw [hH.2.2 _ hq, zero_div, Complex.zero_re]
  refine ⟨b, ?_, hb⟩
  rw [measurementKernel_eq_sum_omitted hH]
  let W : Finset FibreLabel := Finset.univ.filter (fun c => c ∈ physicalOmittedFibres S)
  have himage : W.image physicalFibreLabel = omittedLabels S := by
    ext q
    simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_omittedLabels]
    refine ⟨?_, ?_⟩
    · rintro ⟨c,hc,rfl⟩
      exact hc
    · intro hq
      obtain ⟨c,rfl⟩ := hform q hq
      exact ⟨c,hq,rfl⟩
  rw [← himage, Finset.sum_image (fun _ _ _ _ h => physicalFibreLabel_injective h)]
  let f (c : FibreLabel) := (↑(b (activePauliLabel c.1) c.2) : ℂ) • pauliObservable (physicalFibreLabel c)
  change (∑ c ∈ W, f c) = _
  unfold W
  rw [Finset.sum_filter]
  have hf : (∑ c : FibreLabel, if c ∈ physicalOmittedFibres S then f c else 0) = ∑ c, f c := by
    apply Finset.sum_congr rfl
    rintro ⟨x,w⟩ _
    by_cases hc : (x,w) ∈ physicalOmittedFibres S
    · simp [hc]
    · simp [f, hc, hb x w hc]
  rw [hf, Fintype.sum_prod_type]
  let e : ActiveFour ≃ PauliLabel 2 := Equiv.ofBijective activePauliLabel activePauliLabel_bijective
  unfold activeCentralExpansion
  rw [← Equiv.sum_comp e]
  rfl

/-- A fixed two-active, two-central normal form with spanning active
projections and no three disjoint anticommuting omissions has no
UDP/UDA separation. -/
theorem pauliUDA_of_udp_central_normal_form {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (hNo : ¬ThreeFibrePairs (physicalOmittedFibres S))
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres S)) = ⊤) :
    pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨b,hb,hmiss⟩ := exists_normal_form_expansion hH hform
  have ht : (activeCentralExpansion b).trace = 0 := hb.symm ▸ hH.2.1
  have hp : positiveCount (expansion_hermitian b) = 1 := by
    have htransfer {A B : RegisterMatrix 4} (hAB : A = B)
        (hA : A.IsHermitian) (hB : B.IsHermitian) :
        positiveCount hA = positiveCount hB := by subst B; rfl
    exact (htransfer hb hH.1 (expansion_hermitian b)).symm.trans hpos
  let T := physicalOmittedFibres S
  by_cases hc : ∃ x ≠ 0, fibre T x = univ
  · obtain ⟨α,hα,hc⟩ := hc
    exact no_normal_form_one_positive_of_complete_fibre hUDP T α hα hc hNo hspan
      (fun _ _ h => h) b hmiss ht hp
  · have hmissing (x : ActiveFour) (hx : x ≠ 0) : ∃ w, b (activePauliLabel x) w = 0 := by
      have hne : fibre T x ≠ univ := fun h => hc ⟨x,hx,h⟩
      obtain ⟨w,hw⟩ := exists_permitted_fibre_value (fibre T x)
      rcases hw with h | h
      · exact (hne h).elim
      · exact ⟨w,hmiss x w (fun ht => h (mem_fibre.mpr ht))⟩
    exact no_normal_form_one_positive_of_incomplete_fibres hUDP b hmissing
      (fun x w h => hmiss x w (fun hm => hm h)) ht hp

end PauliTomography

#print axioms PauliTomography.exists_normal_form_expansion
#print axioms PauliTomography.pauliUDA_of_udp_central_normal_form
