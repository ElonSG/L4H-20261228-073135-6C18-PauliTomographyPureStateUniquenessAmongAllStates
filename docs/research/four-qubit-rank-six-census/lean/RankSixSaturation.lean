import RankSixFrequencyCoordinates
import FourCommutingPaulis
import RankEightSupport

open Matrix Finset
open scoped ComplexOrder InnerProductSpace

namespace PauliTomography

private theorem half_energy_le_top_square {H : RegisterMatrix 3}
    (hH : H.IsHermitian) (htrace : H.trace = 0) (hpos : positiveCount hH = 1)
    {j : QubitIndex 3} (hj : 0 < hH.eigenvalues j)
    (s : Finset (PauliLabel 3)) (a : PauliLabel 3 → ℝ)
    (hform : H = ∑ p ∈ s, (a p : ℂ) • pauliObservable p) :
    4 * (∑ p ∈ s, a p ^ 2) ≤ hH.eigenvalues j ^ 2 := by
  have hsum : ∑ i, hH.eigenvalues i = 0 := by
    rw [← trace_re_eq_eigenvalue_sum hH,htrace,Complex.zero_re]
  have hneg (i : QubitIndex 3) (hne : i ≠ j) : hH.eigenvalues i ≤ 0 := by
    by_contra! hi
    exact hne (congrArg Subtype.val
      (Fintype.card_le_one_iff.mp hpos.le ⟨i,hi⟩ ⟨j,hj⟩))
  have hrest : (∑ i ∈ univ.erase j, -hH.eigenvalues i) = hH.eigenvalues j := by
    rw [Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ j), hsum]
    ring
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ.erase j)
    (f := fun i => -hH.eigenvalues i)
    (fun i hi => neg_nonneg.mpr (hneg i (Finset.ne_of_mem_erase hi)))
  rw [hrest] at hsq
  simp only [neg_sq] at hsq
  have htr : (H * H).trace.re ≤ 2 * hH.eigenvalues j ^ 2 := by
    rw [square_trace_re_eq_eigenvalue_square_sum hH,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    linarith
  have henergy : (H * H).trace.re = 8 * (∑ p ∈ s, a p ^ 2) := by
    rw [hform]
    simpa only [show (2 : ℝ)^3 = 8 by norm_num] using pauliSquareTrace s a
  linarith

/-- Equality in the active support bound forces a zero coefficient at a
label that anticommutes with an unmatched label. -/
theorem three_active_saturated_matching_zero_coefficient
    (s : Finset (PauliLabel 3)) (a : PauliLabel 3 → ℝ) {A : RegisterMatrix 3}
    (hA : A.IsHermitian) (ht : A.trace = 0) (hpos : positiveCount hA = 1)
    (hform : A = ∑ p ∈ s, (a p : ℂ) • pauliObservable p)
    (k : ℕ) (e : Fin k × Bool ↪ PauliLabel 3) (he : ∀ z, e z ∈ s)
    (hp : ∀ i, commutationPairing (e (i,false)) (e (i,true)) ≠ 0)
    (hcard : s.card = 4 + k) {q r : PauliLabel 3}
    (hq : q ∈ s) (hr : r ∈ s) (hunmatched : ∀ z, e z ≠ q)
    (hcross : commutationPairing q r ≠ 0) : a r = 0 := by
  classical
  obtain ⟨j,hj⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card {i // 0 < hA.eigenvalues i} by
      change 0 < positiveCount hA
      omega)
  let v : QubitIndex 3 → ℂ := hA.eigenvectorBasis j
  have hv : star v ⬝ᵥ v = 1 := by
    change star (⇑(hA.eigenvectorBasis j)) ⬝ᵥ (⇑(hA.eigenvectorBasis j)) = 1
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal), ite_eq_left rfl]
  let x (p : PauliLabel 3) := vectorExpectation v (pauliObservable p)
  have hunit (p : PauliLabel 3) : x p ^ 2 ≤ 1 :=
    vectorExpectation_involution_sq_le v hv _ (observable_isHermitian p) (observable_square p)
  have htwo (p r : PauliLabel 3) (ha : commutationPairing p r ≠ 0) : x p ^ 2 + x r ^ 2 ≤ 1 :=
    vectorExpectation_anticommuting_sq_le v hv _ _ (observable_isHermitian _)
      (observable_isHermitian _) (observable_square _) (observable_square _)
      (observables_anticommute_of_nonzero_pairing _ _ ha)
  have hbound := sum_sq_le_card_sub_pairs (s.erase q) x k e
    (fun z => Finset.mem_erase.mpr ⟨hunmatched z,he z⟩)
    (fun p _ => hunit p) (fun i => htwo _ _ (hp i))
  have hsize : ((s.erase q).card : ℝ) = 3 + k := by
    rw [Finset.card_erase_of_mem hq,hcard]
    norm_num
  rw [hsize] at hbound
  have hshift : (∑ p ∈ s, x p ^ 2) ≤ 3 + x q ^ 2 := by
    rw [← Finset.sum_erase_add _ _ hq]
    linarith
  have hsum4 : (∑ p ∈ s, x p ^ 2) ≤ 4 := by linarith [hunit q]
  have hval : (∑ p ∈ s, a p * x p) = hA.eigenvalues j := by
    calc
      _ = vectorExpectation v A := by
        conv_rhs => rw [hform]
        exact (vectorExpectation_sum v s a pauliObservable).symm
      _ = _ := by
        unfold vectorExpectation
        have heig : A *ᵥ v = (hA.eigenvalues j : ℂ) • v := hA.mulVec_eigenvectorBasis j
        rw [heig,dotProduct_smul,hv,smul_eq_mul,mul_one,Complex.ofReal_re]
  let E := ∑ p ∈ s, a p ^ 2
  have hlower : 4 * E ≤ hA.eigenvalues j ^ 2 := half_energy_le_top_square hA ht hpos hj s a hform
  have huv := Finset.sum_mul_sq_le_sq_mul_sq s a x
  rw [hval] at huv
  change hA.eigenvalues j ^ 2 ≤ E * (∑ p ∈ s, x p ^ 2) at huv
  have hEge : 0 ≤ E := Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have hE : 0 < E := by
    by_contra! hz
    rw [le_antisymm hz hEge,zero_mul] at huv
    exact (sq_pos_of_pos hj).not_ge huv
  have hqval : x q ^ 2 = 1 := by
    apply (hunit q).antisymm
    by_contra! hz
    have hh := mul_lt_mul_of_pos_left (show (∑ p ∈ s, x p ^ 2) < 4 by linarith) hE
    linarith
  have hrval : x r = 0 := by
    have hh := htwo _ _ hcross
    rw [hqval] at hh
    nlinarith [sq_nonneg (x r)]
  have hremove : (∑ p ∈ s.erase r, a p * x p) = hA.eigenvalues j := by
    rw [← hval,← Finset.sum_erase_add _ _ hr,hrval,mul_zero,add_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s.erase r) a x
  rw [hremove] at hcs
  have hupper : (∑ p ∈ s.erase r, x p ^ 2) ≤ 4 := by
    rw [← Finset.sum_erase_add _ _ hr,hrval,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at hsum4
    exact hsum4
  have hErest : 0 ≤ ∑ p ∈ s.erase r, a p ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm := hcs.trans (mul_le_mul_of_nonneg_left hupper hErest)
  have hexp : (∑ p ∈ s.erase r, a p ^ 2) + a r ^ 2 = E := by
    dsimp [E]
    exact Finset.sum_erase_add _ _ hr
  nlinarith [sq_nonneg (a r)]

/-- A tight active matching and a cross edge from an unmatched observable
exclude a thirteen-omission kernel witness in the one-central chart. -/
theorem no_thirteen_separation_of_tight_frequency_and_cross_edge
    {S : Set (PauliLabel 4)} (hU : pauliUDP S) (hsize : (omittedLabels S).card = 13)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H) (hpos : positiveCount hH.1 = 1)
    (hR : 2 < H.rank) (hform : ∀ q ∉ S, ∃ p b, threeActiveCentralLabel p b = q)
    (L : BinaryPauli 3 →ₗ[ZMod 2] ZMod 2)
    (k : ℕ) (e : Fin k × Bool ↪ PauliLabel 3)
    (he : ∀ z, e z ∈ threeActiveFrequencySupport S L)
    (hp : ∀ i, commutationPairing (e (i,false)) (e (i,true)) ≠ 0)
    (hcard : (threeActiveFrequencySupport S L).card = 4 + k)
    {q r : PauliLabel 3}
    (hq : q ∈ threeActiveFrequencySupport S L) (hr : r ∈ threeActiveFrequencySupport S L)
    (hunmatched : ∀ z, e z ≠ q) (hcross : commutationPairing q r ≠ 0) : False := by
  classical
  obtain ⟨A,hA,ht,hpA,a,hwrite,hcoords⟩ :=
    three_active_frequency_aggregate_with_coordinates hH hpos hR hform L
  have hz := three_active_saturated_matching_zero_coefficient _ a hA ht hpA hwrite k e he hp
    hcard hq hr hunmatched hcross
  have hRlabel : threeActiveCentralLabel r (selectedCentralBit L r) ∈ omittedLabels S :=
    mem_omittedLabels.mpr ((Finset.mem_filter.mp hr).2.2)
  have hne := all_thirteen_kernel_coordinates_nonzero hU hsize hH hpos _ hRlabel
  exact hne ((observableCoordinate_ofReal hH.1 _).symm.trans (by rw [(hcoords r).mp hz]; simp))

end PauliTomography

#print axioms PauliTomography.three_active_saturated_matching_zero_coefficient
#print axioms PauliTomography.no_thirteen_separation_of_tight_frequency_and_cross_edge
