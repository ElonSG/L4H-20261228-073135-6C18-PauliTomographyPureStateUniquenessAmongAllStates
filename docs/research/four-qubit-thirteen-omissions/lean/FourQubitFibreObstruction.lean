import AlignedPauliSum
import CentralBlockShift
import ActiveSymplecticTransport

open Matrix
open scoped ComplexOrder

namespace PauliTomography

private theorem psd_sum {ι : Type*} [Fintype ι] (A : ι → RegisterMatrix 2)
    (hA : ∀ χ, (A χ).PosSemidef) : (∑ χ, A χ).PosSemidef := by
  classical
  apply Matrix.posSemidef_sum
  intro χ _
  exact hA χ

private theorem psd_rank_eq_positiveCount {P : RegisterMatrix 2} (hP : P.PosSemidef) :
    P.rank = positiveCount hP.isHermitian := by
  have hn : negativeCount hP.isHermitian = 0 := by
    unfold negativeCount
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun i => (not_lt_of_ge (hP.eigenvalues_nonneg i.val)) i.property⟩
  simpa only [hn, add_zero] using rank_eq_positiveCount_add_negativeCount hP.isHermitian

/-- Exclude a nonzero trace-zero normal-form obstruction with one complete
active fibre, negative nonzero central blocks, and a positive part of
rank at most one in the zero central block. -/
theorem no_physical_one_positive_of_unique_compatible_fibre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (T : Set FibreLabel)
    (α : ActiveFour) (hα : α ≠ 0)
    (hunique : ∀ x ≠ 0, x ≠ α → fibre T x ≠ Finset.univ)
    (z : ActiveFour →ₗ[ZMod 2] CentralTwo) (hz : CompatibleFibreSelection (fibre T) z)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (hT : ∀ x w, (x,w) ∉ T → b (activePauliLabel x) w = 0)
    (hS : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S → b (activePauliLabel x) w = 0)
    (htrace : (activeCentralExpansion b).trace = 0)
    (P N : RegisterMatrix 2) (hP : P.PosSemidef) (hN : N.PosSemidef)
    (hrank : P.rank ≤ 1) (hne : P - N ≠ 0)
    (hzero : physicalBlock 0 (activeCentralExpansion b) = P - N)
    (hneg : ∀ χ : NonzeroCentral, (-physicalBlock χ (activeCentralExpansion b)).PosSemidef) :
    False := by
  classical
  choose U hU hUchar using (fun χ : NonzeroCentral => exists_walsh_pauli_conjugation z χ)
  let A (χ : NonzeroCentral) := U χ * (-physicalBlock χ (activeCentralExpansion b)) * U χ
  have hA (χ : NonzeroCentral) : (A χ).PosSemidef := by
    simpa only [(hU χ).eq] using (hneg χ).mul_mul_conjTranspose_same (U χ)
  have hblocks (χ : NonzeroCentral) :
      physicalBlock χ (activeCentralExpansion b) = -(U χ * A χ * U χ) := by
    unfold A
    have hu : U χ * U χ = 1 := (hUchar χ).1
    have he (R : RegisterMatrix 2) :
        U χ * (U χ * R * U χ) * U χ = (U χ * U χ) * R * (U χ * U χ) := by
      simp only [Matrix.mul_assoc]
    rw [he, hu, Matrix.one_mul, Matrix.mul_one, neg_neg]
  have hmissing (x : ActiveFour) (hx : x ≠ 0) (hxα : x ≠ α) :
      b (activePauliLabel x) (z x) = 0 := by
    rcases hz x hx with hc | hm
    · exact (hunique x hx hxα hc).elim
    · exact hT x (z x) (fun ht => hm (mem_fibre.mpr ht))
  have hsumA := psd_sum A hA
  have hsumNA : (N + ∑ χ, A χ).PosSemidef := hN.add hsumA
  let K := (P - N) - ∑ χ, A χ
  have hK : K.IsHermitian := (hP.isHermitian.sub hN.isHermitian).sub hsumA.isHermitian
  have hpos : positiveCount hK ≤ 1 := by
    have he : K = P - (N + ∑ χ, A χ) := by unfold K; abel
    have hshift {X Y : RegisterMatrix 2} (heq : X = Y)
        (hX : X.IsHermitian) (hY : Y.IsHermitian) :
        positiveCount hX = positiveCount hY := by subst Y; rfl
    rw [hshift he hK (hP.isHermitian.sub hsumNA.isHermitian)]
    exact (inertia_le_ranks_of_sub hP hsumNA).1.trans hrank
  have hsum :
      (∑ χ, A χ) = P - N :=
    aligned_sum_eq_zero_of_unique_complete_fibre z b (P - N) hzero U A
      (fun χ x => (hUchar χ).2 x) hblocks htrace α hα hmissing hK hpos
  have hPN : (P - N).PosSemidef := hsum ▸ hsumA
  have hrPN : (P - N).rank = 1 := by
    have hle := (inertia_le_ranks_of_sub hP hN).1.trans hrank
    have he := psd_rank_eq_positiveCount hPN
    have hposrank : 0 < (P - N).rank := by
      rw [hPN.isHermitian.rank_eq_card_non_zero_eigs]
      apply Fintype.card_pos_iff.mpr
      by_contra! hz
      apply hne
      apply hPN.isHermitian.eigenvalues_eq_zero_iff.mp
      funext i
      by_contra! hi
      exact hz.false ⟨i,hi⟩
    omega
  obtain ⟨H,hH,ht,hr,hdata⟩ :=
    exists_physical_rank_two_replacement z b (P - N) hPN hrPN hzero U
      (fun χ => ⟨hU χ, (hUchar χ).1⟩)
      (fun χ x => (hUchar χ).2 x) A hA hblocks hsum S hS
  exact pauliUDP_iff_no_rank_two S |>.mp hUDP H ⟨hH,ht,hdata⟩ hr

/-- The physical normal-form obstruction theorem with the single positive
eigenvalue stated directly for the full four-qubit register. -/
theorem no_normal_form_one_positive_of_unique_compatible_fibre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (T : Set FibreLabel)
    (α : ActiveFour) (hα : α ≠ 0)
    (hunique : ∀ x ≠ 0, x ≠ α → fibre T x ≠ Finset.univ)
    (z : ActiveFour →ₗ[ZMod 2] CentralTwo) (hz : CompatibleFibreSelection (fibre T) z)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (hT : ∀ x w, (x,w) ∉ T → b (activePauliLabel x) w = 0)
    (hS : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S → b (activePauliLabel x) w = 0)
    (htrace : (activeCentralExpansion b).trace = 0)
    (hpos : positiveCount (expansion_hermitian b) = 1) :
    False := by
  classical
  let B (χ : CentralTwo) := physicalBlock χ (activeCentralExpansion b)
  let p (χ : CentralTwo) := positiveCount (block_hermitian b χ)
  have hsum : (∑ χ, p χ) = 1 := by
    have he := activeCentralExpansion_eq_blockDiagonal b
    have hBD : ((Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm).IsHermitian :=
      he ▸ expansion_hermitian b
    have h := positiveCount_physical_block_diagonal B (block_hermitian b) hBD
    rw [← h]
    have hshift {X Y : RegisterMatrix 4} (heq : X = Y)
        (hX : X.IsHermitian) (hY : Y.IsHermitian) :
        positiveCount hX = positiveCount hY := by subst Y; rfl
    exact (hshift he (expansion_hermitian b) hBD).symm.trans hpos
  obtain ⟨a,ha⟩ : ∃ a : CentralTwo, 0 < p a := by
    by_contra! h
    have hz : ∑ χ, p χ = 0 := Finset.sum_eq_zero fun χ _ => Nat.eq_zero_of_le_zero (h χ)
    omega
  have hp (χ : CentralTwo) (hχ : χ ≠ a) : p χ = 0 := by
    have hpair : p a + p χ ≤ ∑ ψ, p ψ := by
      calc
        _ = ∑ ψ ∈ ({a,χ} : Finset CentralTwo), p ψ := by simp [Ne.symm hχ]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hpa : p a = 1 := by
    have hle := Finset.single_le_sum (f := p) (fun χ _ => Nat.zero_le (p χ)) (Finset.mem_univ a)
    omega
  obtain ⟨P,N,hP,hN,hr,he⟩ := exists_psd_parts_of_block (block_hermitian b a)
  have hnonzero : P - N ≠ 0 := by
    intro hz
    have he0 : B a = 0 := he.trans hz
    have heigs (i : QubitIndex 2) : (block_hermitian b a).eigenvalues i = 0 :=
      congrFun ((block_hermitian b a).eigenvalues_eq_zero_iff.mpr he0) i
    have hcard : p a = 0 := by
      unfold p positiveCount
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun i => (by simpa only [heigs i.val, lt_self_iff_false] using i.property : False)⟩
    omega
  let b' := centralShift b a
  have hzero : physicalBlock 0 (activeCentralExpansion b') = P - N := by
    unfold b'
    rw [physicalBlock_centralShift, add_zero]
    exact he
  have hneg (χ : NonzeroCentral) : (-physicalBlock χ (activeCentralExpansion b')).PosSemidef := by
    unfold b'
    rw [physicalBlock_centralShift]
    apply neg_psd_of_positiveCount_zero (block_hermitian b (a + χ))
    apply hp
    intro hh
    exact χ.property (add_left_cancel (hh.trans (add_zero a).symm))
  exact no_physical_one_positive_of_unique_compatible_fibre hUDP T α hα hunique z hz b'
    (fun x w hw => by simp [b', centralShift, hT x w hw])
    (fun x w hw => by simp [b', centralShift, hS x w hw])
    ((activeCentralExpansion_centralShift_trace b a).trans htrace)
    P N hP hN (hr.trans hpa).le hnonzero hzero hneg

theorem no_physical_one_positive_of_unique_complete_fibre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (T : Set FibreLabel)
    (α : ActiveFour) (hα : α ≠ 0)
    (hC : fibre T α = Finset.univ)
    (hunique : ∀ x ≠ 0, x ≠ α → fibre T x ≠ Finset.univ)
    (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (hT : ∀ x w, (x,w) ∉ T → b (activePauliLabel x) w = 0)
    (hS : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S → b (activePauliLabel x) w = 0)
    (htrace : (activeCentralExpansion b).trace = 0)
    (P N : RegisterMatrix 2) (hP : P.PosSemidef) (hN : N.PosSemidef)
    (hrank : P.rank ≤ 1) (hne : P - N ≠ 0)
    (hzero : physicalBlock 0 (activeCentralExpansion b) = P - N)
    (hneg : ∀ χ : NonzeroCentral, (-physicalBlock χ (activeCentralExpansion b)).PosSemidef) : False := by
  obtain ⟨z,hz⟩ := compatible_fibre_of_any_complete_direction α hα hC hNo hspan
  exact no_physical_one_positive_of_unique_compatible_fibre hUDP T α hα hunique z hz b hT hS htrace
    P N hP hN hrank hne hzero hneg

theorem no_normal_form_one_positive_of_unique_complete_fibre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (T : Set FibreLabel)
    (α : ActiveFour) (hα : α ≠ 0)
    (hC : fibre T α = Finset.univ)
    (hunique : ∀ x ≠ 0, x ≠ α → fibre T x ≠ Finset.univ)
    (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (hT : ∀ x w, (x,w) ∉ T → b (activePauliLabel x) w = 0)
    (hS : ∀ x w, activeCentralLabel (activePauliLabel x) w ∈ S → b (activePauliLabel x) w = 0)
    (htrace : (activeCentralExpansion b).trace = 0)
    (hpos : positiveCount (expansion_hermitian b) = 1) : False := by
  obtain ⟨z,hz⟩ := compatible_fibre_of_any_complete_direction α hα hC hNo hspan
  exact no_normal_form_one_positive_of_unique_compatible_fibre hUDP T α hα hunique z hz b hT hS htrace hpos

end PauliTomography

#print axioms PauliTomography.no_physical_one_positive_of_unique_complete_fibre
#print axioms PauliTomography.no_normal_form_one_positive_of_unique_complete_fibre
#print axioms PauliTomography.no_normal_form_one_positive_of_unique_compatible_fibre
