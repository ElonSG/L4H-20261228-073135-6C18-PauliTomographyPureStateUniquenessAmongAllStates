import RankFourCompatibleFour
import FourQubitRankFourClifford
import CompleteFibreGeometry
import AmbientCentralPair
import TwelveOmissionCandidate

open Matrix Finset Unitary

namespace PauliTomography

private theorem commuting_complete_of_no_four {T : Set FibreLabel} (hNo : ¬ FourFibrePairs T)
    (x y : ActiveFour) (hx : fibre T x = univ) (hy : fibre T y = univ) : activePairing x y = 0 := by
  classical
  by_contra hxy
  have hd : x ≠ y := fun h => hxy (h ▸ activePairing_alternating x)
  let c : Fin 4 ≃ CentralTwo := Fintype.equivOfCardEq (by simp [CentralTwo])
  let e (z : Fin 4 × Bool) := ((if z.2 then y else x),c z.1)
  have he : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,d⟩ hij
    have hi : i = j := c.injective (congrArg Prod.snd hij)
    subst j
    cases b <;> cases d
    · rfl
    · exact (hd (congrArg Prod.fst hij)).elim
    · exact (hd (congrArg Prod.fst hij).symm).elim
    · rfl
  apply hNo
  refine ⟨⟨e,he⟩,?_,fun _ => hxy⟩
  rintro ⟨i,b⟩
  cases b
  · exact mem_fibre.mp (hx ▸ mem_univ (c i))
  · exact mem_fibre.mp (hy ▸ mem_univ (c i))

private theorem unique_complete_of_no_four {S : Set (PauliLabel 4)} (hUDP : pauliUDP S)
    (T : Set FibreLabel) (hNo : ¬ FourFibrePairs T)
    (homit : ∀ x z, (x,z) ∈ T → activeCentralLabel (activePauliLabel x) z ∉ S)
    (x : ActiveFour) (hx0 : x ≠ 0) (hx : fibre T x = univ) :
    ∀ y ≠ 0, y ≠ x → fibre T y ≠ univ := by
  intro y hy0 hyx hy
  exact not_udp_of_two_commuting_complete_fibres T homit x y hx0 hy0 hyx.symm hx hy
    (commuting_complete_of_no_four hNo x y hx hy) hUDP

/-- Three anticommuting pairs are allowed in the rank-four physical
normal form. The UDP hypothesis still implies UDA when four pairs are absent. -/
theorem pauliUDA_of_udp_central_no_four_pairs {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S)
    (hform : ∀ q ∉ S, ∃ c, physicalFibreLabel c = q)
    (hNo : ¬ FourFibrePairs (physicalOmittedFibres S))
    (hspan : Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres S)) = ⊤) :
    pauliUDA S := by
  classical
  by_contra hbad
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  obtain ⟨b,hb,hmiss⟩ := exists_normal_form_expansion hH hform
  have ht : (activeCentralExpansion b).trace = 0 := hb.symm ▸ hH.2.1
  have hp : positiveCount (expansion_hermitian b) = 1 := by
    have htransfer {A B : RegisterMatrix 4} (hAB : A = B)
        (hA : A.IsHermitian) (hB : B.IsHermitian) : positiveCount hA = positiveCount hB := by subst B; rfl
    exact (htransfer hb hH.1 (expansion_hermitian b)).symm.trans hpos
  let T := physicalOmittedFibres S
  by_cases hc : ∃ x ≠ 0, fibre T x = univ
  · obtain ⟨α,hα,hc⟩ := hc
    have huniq := unique_complete_of_no_four hUDP T hNo (fun _ _ h => h) α hα hc
    obtain ⟨z,hz⟩ := compatible_fibre_of_no_four_pairs α hα hc hNo hspan
    exact no_normal_form_one_positive_of_unique_compatible_fibre hUDP T α hα huniq z hz b
      hmiss (fun x w h => hmiss x w (fun hm => hm h)) ht hp
  · have hmissing (x : ActiveFour) (hx : x ≠ 0) : ∃ w, b (activePauliLabel x) w = 0 := by
      have hne : fibre T x ≠ univ := fun h => hc ⟨x,hx,h⟩
      obtain ⟨w,hw⟩ := exists_permitted_fibre_value (fibre T x)
      rcases hw with h | h
      · exact (hne h).elim
      · exact ⟨w,hmiss x w (fun ht => h (mem_fibre.mpr ht))⟩
    exact no_normal_form_one_positive_of_incomplete_fibres hUDP b hmissing
      (fun x w h => hmiss x w (fun hm => hm h)) ht hp

private theorem no_four_physical_of_original {S : Set (PauliLabel 4)} (e : PauliLabel 4 ≃ PauliLabel 4)
    (he : ∀ p q, commutationPairing (e p) (e q) = commutationPairing p q)
    (hNo : ¬∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ¬ FourFibrePairs (physicalOmittedFibres (e '' S)) := by
  rintro ⟨f,hf,hpair⟩
  let g : Fin 4 × Bool ↪ PauliLabel 4 :=
    f.trans ((⟨physicalFibreLabel,physicalFibreLabel_injective⟩ : FibreLabel ↪ PauliLabel 4).trans e.symm.toEmbedding)
  apply hNo
  refine ⟨g,?_,?_⟩
  · intro i hi
    apply hf i
    exact ⟨g i,hi,e.apply_symm_apply _⟩
  · intro i
    rw [← he]
    change commutationPairing (e (e.symm (physicalFibreLabel (f (i,false)))))
      (e (e.symm (physicalFibreLabel (f (i,true))))) ≠ 0
    rw [e.apply_symm_apply,e.apply_symm_apply,physicalFibreLabel_pairing]
    exact hpair i

/-- At rank four, any possible separation has at least four disjoint
anticommuting omitted pairs, regardless of the number of omitted labels. -/
theorem four_qubit_uda_rank_four_of_no_four_pairs {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 4)
    (hNo : ¬∃ f : Fin 4 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) : pauliUDA S := by
  classical
  have hc : ∃ a b : BinaryPauli 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ frozenBinaryPairing a b = 0 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0 := by
    by_cases hspan : 6 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)
    · exact exists_central_pair_of_rank_gap S (by omega)
    · exact exists_central_pair_of_small_span S (by omega)
  obtain ⟨a,b,ha,hb,hab,hpair,hcomm⟩ := hc
  obtain ⟨U,e,s,hs,hU,hform,hpres⟩ := exists_central_clifford_alignment a b ha hb hab hpair hcomm
  have he (p q : PauliLabel 4) : commutationPairing (e p) (e q) = commutationPairing p q := by
    simp only [commutationPairing_eq_binary,hpres]
  have hu := (pauliUDP_signed_unitary_iff U e s hs hU S).mpr hUDP
  have hgood := pauliUDA_of_udp_central_no_four_pairs hu hform (no_four_physical_of_original e he hNo)
    (physical_active_span_of_original_rank_four e he hform hrank.ge)
  by_contra hbad
  obtain ⟨H,hH,hpos,_⟩ := exists_one_positive_kernel_of_udp_not_uda hUDP hbad
  let C := conjStarAlgAut ℂ (RegisterMatrix 4) U
  have hk : InMeasurementKernel (e '' S) (C H) :=
    (inMeasurementKernel_signed_unitary_iff U e s hs hU S H).mpr hH
  have hp : positiveCount hk.1 = 1 := (positiveCount_unitary_register U H hH.1 hk.1).trans hpos
  have hn : C H ≠ 0 := by
    intro h
    have hz := hk.1.eigenvalues_eq_zero_iff.mpr h
    have hcard : positiveCount hk.1 = 0 := by
      unfold positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [congrFun hz i.val,Pi.zero_apply,lt_self_iff_false] using i.property : False)⟩
    omega
  have hbound := ((pauliUDA_iff_inertia (e '' S)).mp hgood _ hk hn).1
  omega

/-- With twelve omissions, rank four already implies UDA under UDP. -/
theorem four_qubit_uda_of_udp_twelve_rank_four {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hrank : (omittedCommutationMatrix S).rank = 4)
    (hcard : (omittedLabels S).card = 12) : pauliUDA S := by
  by_contra hbad
  exact hbad (four_qubit_uda_rank_four_of_no_four_pairs hUDP hrank
    (four_qubit_exactly_twelve_has_three_pairs hUDP hbad hcard).2)

/-- A possible four-qubit separation with exactly twelve omissions
must have rank six for the omitted commutation form. -/
theorem four_qubit_exactly_twelve_rank_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) (hcard : (omittedLabels S).card = 12) :
    (omittedCommutationMatrix S).rank = 6 := by
  rcases four_qubit_exactly_twelve_rank_four_or_six hUDP hbad hcard with h | h
  · exact (hbad (four_qubit_uda_of_udp_twelve_rank_four hUDP h hcard)).elim
  · exact h

end PauliTomography

#print axioms PauliTomography.four_qubit_uda_rank_four_of_no_four_pairs
#print axioms PauliTomography.four_qubit_exactly_twelve_rank_six
