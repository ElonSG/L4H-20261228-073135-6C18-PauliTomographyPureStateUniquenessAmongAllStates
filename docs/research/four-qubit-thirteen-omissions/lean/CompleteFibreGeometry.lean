import FourQubitFibreObstruction

open Matrix Unitary
open scoped ComplexOrder

namespace PauliTomography

private def threeBits : Fin 3 ↪ CentralTwo :=
  ⟨fun i => fun j => if j = 0 then ((i.val / 2 : ℕ) : ZMod 2)
    else ((i.val % 2 : ℕ) : ZMod 2), by decide⟩

private theorem three_pairs_of_complete_pair (T : Set FibreLabel) (x y : ActiveFour)
    (hx : fibre T x = Finset.univ) (hy : fibre T y = Finset.univ)
    (hxy : activePairing x y ≠ 0) : ThreeFibrePairs T := by
  classical
  have hd : x ≠ y := by
    intro h
    subst y
    apply hxy
    have e : ∀ (a b : ZMod 2), a * b + b * a = 0 := by decide
    unfold activePairing
    rw [e, zero_add, e]
  let e : Fin 3 × Bool ↪ FibreLabel :=
    ⟨fun i => (if i.2 then y else x, threeBits i.1), by
      rintro ⟨i,a⟩ ⟨j,c⟩ h
      have hij : i = j := threeBits.injective (congrArg Prod.snd h)
      subst j
      cases a <;> cases c
      · rfl
      · exact (hd (congrArg Prod.fst h)).elim
      · exact (hd (congrArg Prod.fst h).symm).elim
      · rfl⟩
  refine ⟨e, ?_, fun _ => hxy⟩
  rintro ⟨i,a⟩
  cases a
  · exact mem_fibre.mp (hx ▸ Finset.mem_univ (threeBits i))
  · exact mem_fibre.mp (hy ▸ Finset.mem_univ (threeBits i))

/-- Complete fibres commute when three disjoint pairs are forbidden. -/
theorem pairing_eq_zero_of_complete_fibres (T : Set FibreLabel) (hNo : ¬ThreeFibrePairs T)
    (x y : ActiveFour) (hx : fibre T x = Finset.univ) (hy : fibre T y = Finset.univ) :
    activePairing x y = 0 := by
  by_contra hxy
  exact hNo (three_pairs_of_complete_pair T x y hx hy hxy)

private theorem active_sum_rank_two (x y : ActiveFour)
    (hne : x ≠ y) (hxy : activePairing x y = 0) :
    (pauliObservable (activePauliLabel x) + pauliObservable (activePauliLabel y)).rank = 2 := by
  classical
  let A := pauliObservable (activePauliLabel x)
  let B := pauliObservable (activePauliLabel y)
  have hA : A.IsHermitian := observable_isHermitian _
  have hB : B.IsHermitian := observable_isHermitian _
  have hAB : A * B = B * A := active_pauli_commute x y hxy
  have hAA : A * A = 1 := active_pauli_square _
  have hBB : B * B = 1 := active_pauli_square _
  have hprod : (A * B).IsHermitian := by
    change (A * B)ᴴ = A * B
    rw [Matrix.conjTranspose_mul, hA.eq, hB.eq, hAB]
  have hprod_sq : (A * B) * (A * B) = 1 := by
    calc
      _ = A * (B * A) * B := by simp only [Matrix.mul_assoc]
      _ = A * (A * B) * B := by rw [← hAB]
      _ = (A * A) * (B * B) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAA, hBB, Matrix.mul_one]
  have hprod_trace : (A * B).trace = 0 := by
    have h := pauliTraceOrthogonal 2 (activePauliLabel x) (activePauliLabel y)
    rw [ite_eq_right (fun e => hne (activePauliLabel_bijective.1 e))] at h
    exact h
  have hpos : positiveCount hprod = 2 := by
    apply positiveCount_of_traceless_scaled_involution (A * B) hprod hprod_trace 1 one_ne_zero
    simpa using hprod_sq
  have hrP : (1 + A * B).rank = positiveCount hprod := by
    let C := conjStarAlgAut ℂ (RegisterMatrix 2) (star hprod.eigenvectorUnitary)
    let eigs := hprod.eigenvalues
    have hdiag : C (A * B) = Matrix.diagonal (fun i => (eigs i : ℂ)) :=
      hprod.conjStarAlgAut_star_eigenvectorUnitary
    have hsq := congrArg C hprod_sq
    rw [map_mul, hdiag, map_one, Matrix.diagonal_mul_diagonal] at hsq
    have hsign (i : QubitIndex 2) : eigs i = 1 ∨ eigs i = -1 := by
      have hi := congrArg (fun M : RegisterMatrix 2 => M i i) hsq
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul] at hi
      have hr : eigs i * eigs i = 1 := Complex.ofReal_injective hi
      have hm : (eigs i - 1) * (eigs i + 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp hm).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    have hdiag' : C (1 + A * B) = Matrix.diagonal (fun i => (1 : ℂ) + (eigs i : ℂ)) := by
      rw [map_add, map_one, hdiag, ← Matrix.diagonal_one, Matrix.diagonal_add]
    have hrank : (C (1 + A * B)).rank = (1 + A * B).rank := by
      unfold C
      rw [conjStarAlgAut_apply, ← Unitary.coe_star,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := star (star hprod.eigenvectorUnitary)))),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := star hprod.eigenvectorUnitary)))]
    rw [← hrank, hdiag', Matrix.rank_diagonal]
    unfold positiveCount
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    change (1 : ℂ) + (eigs i : ℂ) ≠ 0 ↔ 0 < eigs i
    rcases hsign i with h | h <;> norm_num [h]
  have heq : A * (1 + A * B) = A + B := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have hu : IsUnit A := ⟨⟨A,A,hAA,hAA⟩,rfl⟩
  rw [← heq, Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    hrP, hpos]

/-- Two distinct complete nonidentity fibres yield a rank-two measurement
kernel matrix whenever the omitted labels exclude three anticommuting pairs. -/
theorem not_udp_of_two_commuting_complete_fibres {S : Set (PauliLabel 4)} (T : Set FibreLabel)
    (homit : ∀ x z, (x,z) ∈ T → activeCentralLabel (activePauliLabel x) z ∉ S)
    (x y : ActiveFour) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (hx : fibre T x = Finset.univ) (hy : fibre T y = Finset.univ) (hpair : activePairing x y = 0) :
    ¬pauliUDP S := by
  classical
  let A := pauliObservable (activePauliLabel x) + pauliObservable (activePauliLabel y)
  let B (ψ : CentralTwo) := if ψ = 0 then A else 0
  let H := (Matrix.blockDiagonal B).submatrix blockIndexEquiv.symm blockIndexEquiv.symm
  have hA : A.IsHermitian := (observable_isHermitian _).add (observable_isHermitian _)
  have hH : H.IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    change (Matrix.blockDiagonal B)ᴴ = Matrix.blockDiagonal B
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext ψ
    by_cases hp : ψ = 0 <;> simp [B, hp, hA.eq]
  have hrtr := singlePhysicalBlock_rank_trace 0 A
  change H.rank = A.rank ∧ H.trace = A.trace at hrtr
  have hr : H.rank = 2 :=
    hrtr.1.trans (active_sum_rank_two x y hxy hpair)
  have htr : H.trace = 0 := by
    rw [hrtr.2]
    unfold A
    rw [Matrix.trace_add, trace_active_nonzero x hx0, trace_active_nonzero y hy0, zero_add]
  intro hUDP
  apply pauliUDP_iff_no_rank_two S |>.mp hUDP H _ hr
  refine ⟨hH,htr,?_⟩
  intro q hq
  by_cases htrans : ∃ a : Fin 2, q (Fin.natAdd 2 a) = 1 ∨ q (Fin.natAdd 2 a) = 2
  · obtain ⟨a,ha⟩ := htrans
    exact blockDiagonal_transverse_pairing_eq_zero _ q a ha
  have hcentral (a : Fin 2) : q (Fin.natAdd 2 a) = 0 ∨ q (Fin.natAdd 2 a) = 3 := by
    have hlocal : ∀ k : Fin 4, ¬(k = 1 ∨ k = 2) → k = 0 ∨ k = 3 := by decide
    exact hlocal (q (Fin.natAdd 2 a)) (not_exists.mp htrans a)
  let p : PauliLabel 2 := fun a => q (Fin.castAdd 2 a)
  let w : CentralTwo := fun a => if q (Fin.natAdd 2 a) = 0 then 0 else 1
  have hqeq : activeCentralLabel p w = q := by
    funext a
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ a
    · intro a
      exact Fin.append_left _ _ _
    · intro a
      change Fin.append p (fun a => if w a = 0 then (0 : Fin 4) else 3) (Fin.natAdd 2 a) = _
      rw [Fin.append_right]
      change (if (if q (Fin.natAdd 2 a) = 0 then (0 : ZMod 2) else 1) = 0 then 0 else 3) =
        q (Fin.natAdd 2 a)
      rcases hcentral a with ha | ha <;> rw [ha] <;> decide
  have hpx : p ≠ activePauliLabel x := by
    intro he
    apply homit x w (mem_fibre.mp (hx ▸ Finset.mem_univ w))
    rwa [← he, hqeq]
  have hpy : p ≠ activePauliLabel y := by
    intro he
    apply homit y w (mem_fibre.mp (hy ▸ Finset.mem_univ w))
    rwa [← he, hqeq]
  rw [← hqeq]
  unfold H
  rw [blockDiagonal_observable_pairing]
  apply Finset.sum_eq_zero
  intro ψ _
  by_cases hp : ψ = 0
  · have hfirst := pauliTraceOrthogonal 2 p (activePauliLabel x)
    have hsecond := pauliTraceOrthogonal 2 p (activePauliLabel y)
    rw [ite_eq_right hpx] at hfirst
    rw [ite_eq_right hpy] at hsecond
    subst ψ
    simp [B, A, Matrix.mul_add, Matrix.trace_add, hfirst, hsecond]
  · simp [B, hp]

theorem not_udp_of_two_complete_fibres {S : Set (PauliLabel 4)} (T : Set FibreLabel)
    (hNo : ¬ThreeFibrePairs T)
    (homit : ∀ x z, (x,z) ∈ T → activeCentralLabel (activePauliLabel x) z ∉ S)
    (x y : ActiveFour) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (hx : fibre T x = Finset.univ) (hy : fibre T y = Finset.univ) :
    ¬pauliUDP S :=
  not_udp_of_two_commuting_complete_fibres T homit x y hx0 hy0 hxy hx hy
    (pairing_eq_zero_of_complete_fibres T hNo x y hx hy)

/-- Under UDP and the matching bound, a complete nonzero fibre is unique. -/
theorem unique_complete_fibre_of_udp {S : Set (PauliLabel 4)} (hUDP : pauliUDP S)
    (T : Set FibreLabel) (hNo : ¬ThreeFibrePairs T)
    (homit : ∀ x z, (x,z) ∈ T → activeCentralLabel (activePauliLabel x) z ∉ S)
    (x : ActiveFour) (hx0 : x ≠ 0) (hx : fibre T x = Finset.univ) :
    ∀ y ≠ 0, y ≠ x → fibre T y ≠ Finset.univ := by
  intro y hy0 hyx hy
  exact not_udp_of_two_complete_fibres T hNo homit x y hx0 hy0 (Ne.symm hyx) hx hy hUDP

/-- In the physical rank-four normal form, UDP rules out a one-positive
kernel obstruction when some nonzero fibre is complete. -/
theorem no_normal_form_one_positive_of_complete_fibre {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (T : Set FibreLabel)
    (α : ActiveFour) (hα : α ≠ 0) (hC : fibre T α = Finset.univ)
    (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤)
    (homit : ∀ x w, (x,w) ∈ T → activeCentralLabel (activePauliLabel x) w ∉ S)
    (b : PauliLabel 2 → CentralTwo → ℝ)
    (hT : ∀ x w, (x,w) ∉ T → b (activePauliLabel x) w = 0)
    (htrace : (activeCentralExpansion b).trace = 0)
    (hpos : positiveCount (expansion_hermitian b) = 1) :
    False := by
  exact no_normal_form_one_positive_of_unique_complete_fibre hUDP T α hα hC
    (unique_complete_fibre_of_udp hUDP T hNo homit α hα hC) hNo hspan b hT
    (fun x w hm => hT x w (fun h => homit x w h hm)) htrace hpos

end PauliTomography

#print axioms PauliTomography.pairing_eq_zero_of_complete_fibres
#print axioms PauliTomography.not_udp_of_two_commuting_complete_fibres
#print axioms PauliTomography.not_udp_of_two_complete_fibres
#print axioms PauliTomography.unique_complete_fibre_of_udp
#print axioms PauliTomography.no_normal_form_one_positive_of_complete_fibre
