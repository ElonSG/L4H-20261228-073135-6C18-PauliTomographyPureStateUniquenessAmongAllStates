import FourteenDiamondRadius
import FourteenFrozenBoundary
import RankEightPauliCube
import CubeBlockMass

open Matrix Finset

namespace PauliTomography
namespace FourteenDiamond

-- The local tail coordinates and entry computations follow
-- RankEightSingleActive.lean in the rank-eight thirteen-omission bundle.
private def oneIndex : Fin 2 ≃ QubitIndex 1 :=
  (Equiv.funUnique (Fin 1) (Fin 2)).symm

private def physicalIndex : Fin 2 × CentralThree ≃ QubitIndex 4 :=
  (Equiv.prodCongr oneIndex (Equiv.refl _)).trans singleActiveIndexEquiv

private def tail (q : PauliLabel 4) : CentralThree :=
  fun i => pauliPhase q i.succ

private theorem succ_eq_natAdd (i : Fin 3) : i.succ = Fin.natAdd 1 i := by
  apply Fin.ext
  simp [Nat.add_comm]

private theorem physicalIndex_tail (a : Fin 2) (χ : CentralThree) (i : Fin 3) :
    binaryRegisterEquiv 4 (physicalIndex (a,χ)) i.succ = χ i := by
  rw [succ_eq_natAdd]
  change ZMod.finEquiv 2
    (Fin.append (fun _ : Fin 1 => a) (fun j => (ZMod.finEquiv 2).symm (χ j)) (Fin.natAdd 1 i)) = _
  rw [Fin.append_right,RingEquiv.apply_symm_apply]

private theorem physicalIndex_head (a : Fin 2) (χ : CentralThree) :
    binaryRegisterEquiv 4 (physicalIndex (a,χ)) 0 = ZMod.finEquiv 2 a := rfl

private theorem off_block_entry (q : PauliLabel 4) (χ ψ : CentralThree) (a b : Fin 2) :
    pauliObservable q (physicalIndex (a,χ)) (physicalIndex (b,ψ)) =
      singlePauli (q 0) a b *
        ∏ i : Fin 3, singlePauli (q i.succ) ((ZMod.finEquiv 2).symm (χ i))
          ((ZMod.finEquiv 2).symm (ψ i)) := by
  change (∏ i : Fin 4, singlePauli (q i) (physicalIndex (a,χ) i) (physicalIndex (b,ψ) i)) = _
  rw [Fin.prod_univ_succ]
  rfl

private theorem single_pauli_det_ne_zero (k : Fin 4) :
    (Matrix.of (singlePauli k)).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  fin_cases k <;> norm_num [singlePauli, Matrix.of_apply, ← pow_two, Complex.I_sq]

private theorem tail_diagonal_labels (q : PauliLabel 4)
    (h : ∀ i : Fin 3, pauliFlip q i.succ = 0) :
    singleActiveCentralLabel (fun _ => q 0) (tail q) = q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · nth_rw 1 [succ_eq_natAdd]
    change Fin.append (fun _ : Fin 1 => q 0) (fun j => if tail q j = 0 then (0 : Fin 4) else 3)
        (Fin.natAdd 1 j) = q j.succ
    rw [Fin.append_right]
    exact (show ∀ p : Fin 4, (letterBinary p).1 = 0 →
      (if (letterBinary p).2 = 0 then (0 : Fin 4) else 3) = p by decide) (q j.succ) (h j)

private theorem block_entry_diagonal_tail (q : PauliLabel 4)
    (hz : ∀ i : Fin 3, pauliFlip q i.succ = 0)
    (χ : CentralThree) (a b : Fin 2) :
    pauliObservable q (physicalIndex (a,χ)) (physicalIndex (b,χ)) =
      (binaryWalsh (tail q) χ : ℂ) * singlePauli (q 0) a b := by
  conv_lhs => rw [← tail_diagonal_labels q hz]
  change (∏ i : Fin (1+3), singlePauli (singleActiveCentralLabel (fun _ => q 0) (tail q) i)
    (Fin.append (fun _ : Fin 1 => a) (fun j => (ZMod.finEquiv 2).symm (χ j)) i)
    (Fin.append (fun _ : Fin 1 => b) (fun j => (ZMod.finEquiv 2).symm (χ j)) i)) = _
  rw [Fin.prod_univ_add]
  simp only [singleActiveCentralLabel,Fin.append_left,Fin.append_right,Fin.prod_univ_one]
  rw [mul_comm]
  congr 1
  unfold binaryWalsh
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h (a b : ZMod 2) :
      singlePauli (if a = 0 then 0 else 3) ((ZMod.finEquiv 2).symm b) ((ZMod.finEquiv 2).symm b) =
        (bitSign (a*b) : ℂ) := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b with rfl | rfl <;>
      norm_num [singlePauli,bitSign,show (ZMod.finEquiv 2).symm 0 = 0 by rfl,
        show (ZMod.finEquiv 2).symm 1 = 1 by rfl,show (1 : ZMod 2) ≠ 0 by decide]
  exact h _ _

private theorem block_entry_zero_of_different_tails (q : PauliLabel 4)
    (χ ψ : CentralThree) (a b : Fin 2)
    (h : ψ ≠ χ + (fun i : Fin 3 => pauliFlip q i.succ)) :
    pauliObservable q (physicalIndex (a,χ)) (physicalIndex (b,ψ)) = 0 := by
  by_contra! hn
  have he := (pauliObservable_entry_ne_zero_iff q _ _).mp hn
  refine h (funext fun i => ?_)
  have hh := congrFun he i.succ
  rwa [Pi.add_apply,physicalIndex_tail,physicalIndex_tail] at hh

private theorem singlePauli_identity_entry (a b : Fin 2) :
    singlePauli 0 a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
  simp [singlePauli,Matrix.one_apply]

private theorem regroup_four_pauli (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ)
    (z : Fin 4 → CentralThree) (χ : CentralThree) (a b : Fin 2) :
    (∑ i, ((c i * binaryWalsh (z i) χ : ℝ) : ℂ) * singlePauli (p i).succ a b) =
      ∑ k, (activeCoordinate p c z χ k : ℂ) * singlePauli k.succ a b := by
  classical
  simp only [activeCoordinate,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (p i)]
  · simp
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),Complex.ofReal_zero,zero_mul]
  · simp

private theorem two_matrix_trace_det (B : Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℝ) (d : Fin 3 → ℝ)
    (h : ∀ a b, B a b = (t : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b +
      ∑ i : Fin 3, (d i : ℂ) * singlePauli i.succ a b) :
    B.trace.re = 2*t ∧ B.det.re = t^2 - ∑ i : Fin 3, (d i)^2 := by
  have hb0 := h 0 0
  have hb1 := h 0 1
  have hb2 := h 1 0
  have hb3 := h 1 1
  have hS (f : Fin 3 → ℂ) : (∑ i, f i) = f 0 + f 1 + f 2 := by simp [Fin.sum_univ_succ]; abel
  rw [hS] at hb0 hb1 hb2 hb3
  norm_num [singlePauli, Matrix.one_apply] at hb0 hb1 hb2 hb3
  constructor
  · rw [Matrix.trace_fin_two,hb0,hb3]
    simp [Complex.add_re]
    ring
  · have hd (f : Fin 3 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := by
      simp [Fin.sum_univ_succ]
      abel
    rw [Matrix.det_fin_two,hb0,hb1,hb2,hb3,hd]
    simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.I_re,Complex.I_im]
    ring

private def centralUnit (i : Fin 3) : CentralThree := Pi.single i 1

private def sectorParity (χ : CentralThree) : ZMod 2 := ∑ i, χ i

private theorem sectorParity_add_unit (χ : CentralThree) (i : Fin 3) :
    sectorParity (χ+centralUnit i) = sectorParity χ + 1 := by
  simp [sectorParity,centralUnit,Finset.sum_add_distrib]

private theorem binary_no_add_one (x : ZMod 2) : x ≠ x+1 :=
  (show ∀ x : ZMod 2, x ≠ x+1 by decide) x

/-- The anticommuting edges of the diamond on four vertices. The only
nonadjacent pair of distinct vertices is 0 and 1. -/
def DiamondEdge (i j : Fin 4) : Prop :=
  i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)

private theorem tail_pairing_ne_zero_iff (p q : PauliLabel 4)
    (hp : ∀ i : Fin 3, pauliFlip p i.succ = 0) (hq : ∀ i : Fin 3, pauliFlip q i.succ = 0) :
    commutationPairing p q ≠ 0 ↔ p 0 ≠ 0 ∧ q 0 ≠ 0 ∧ p 0 ≠ q 0 := by
  rw [commutationPairing_eq_binary]
  unfold frozenBinaryPairing
  rw [Fin.sum_univ_succ]
  have hz : (∑ i : Fin 3, ((frozenBinaryEquiv 4 p i.succ).1 * (frozenBinaryEquiv 4 q i.succ).2 +
      (frozenBinaryEquiv 4 p i.succ).2 * (frozenBinaryEquiv 4 q i.succ).1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change pauliFlip p i.succ * pauliPhase q i.succ + pauliPhase p i.succ * pauliFlip q i.succ = _
    simp [hp,hq]
  rw [hz, add_zero]
  exact (show ∀ a b : Fin 4,
    (letterBinary a).1 * (letterBinary b).2 + (letterBinary a).2 * (letterBinary b).1 ≠ 0 ↔
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b by decide) (p 0) (q 0)

private theorem nonzero_active (q : Fin 4 ↪ PauliLabel 4) (edge : Fin 4 → Fin 4 → Prop)
    (hTail : ∀ i (j : Fin 3), pauliFlip (q i) j.succ = 0)
    (hEdges : ∀ i j, commutationPairing (q i) (q j) ≠ 0 ↔ edge i j)
    (hNeighbor : ∀ i, ∃ j, edge i j)
    (i : Fin 4) : q i 0 ≠ 0 := by
  obtain ⟨j, hj⟩ := hNeighbor i
  exact ((tail_pairing_ne_zero_iff _ _ (hTail i) (hTail j)).mp ((hEdges i j).mpr hj)).1

/-- Bounds on the block radii obtained from the four-vertex active graph. -/
def FourBlockRadiusBound (edge : Fin 4 → Fin 4 → Prop) : Prop :=
  ∀ (p : Fin 4 → ActiveAxis) (c : Fin 4 → ℝ) (z : Fin 4 → CentralThree),
    (∀ i j, p i ≠ p j ↔ edge i j) → Function.Injective (fun i => (p i, z i)) →
    (∀ i, c i ≠ 0) →
    let r χ := Real.sqrt (∑ a : ActiveAxis, (activeCoordinate p c z χ a)^2)
    ∃ R : ℝ, 0 < R ∧ (∀ χ, r χ ≤ R) ∧ 4 * R ≤ ∑ χ, r χ

/-- The radius bound excludes a one-positive kernel witness with seven
central labels and a four-label active graph. -/
theorem aligned_four_not_one_positive {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (A : Finset (PauliLabel 4)) (q : Fin 4 ↪ PauliLabel 4)
    (hA : A ⊆ omittedLabels S) (hQ : ∀ i, q i ∈ omittedLabels S)
    (hAc : A.card = 7) (hDis : Disjoint A (univ.image q))
    (hA0 : ∀ p ∈ A, p 0 = 0)
    (hTail : ∀ p ∈ A ∪ univ.image q, ∀ i : Fin 3, pauliFlip p i.succ = 0)
    (edge : Fin 4 → Fin 4 → Prop)
    (hEdges : ∀ i j, commutationPairing (q i) (q j) ≠ 0 ↔ edge i j)
    (hNeighbor : ∀ i, ∃ j, edge i j) (hRadius : FourBlockRadiusBound edge) :
    positiveCount hH.1 ≠ 1 := by
  classical
  intro hInertia
  let Z := A ∪ univ.image q
  have hZsub : Z ⊆ omittedLabels S :=
    Finset.union_subset hA (fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hQ i)
  have hZCard : Z.card = 11 := by
    rw [show Z = A ∪ univ.image q from rfl, Finset.card_union_of_disjoint hDis, hAc,
      Finset.card_image_of_injective _ q.injective, Finset.card_univ, Fintype.card_fin]
  have hRemaining : ((omittedLabels S) \ Z).card = 3 := by
    rw [Finset.card_sdiff_of_subset hZsub, hCard, hZCard]
  let succEmb : Fin 3 ↪ Fin 4 := ⟨Fin.succ, Fin.succ_injective _⟩
  obtain ⟨off, B, hOff, hB⟩ := rank_eight_complement_flips_basis hRank succEmb Z hTail hRemaining
  let F := B.equivFun.symm
  have hFlip (i : Fin 3) : (fun j : Fin 3 => pauliFlip (off i) j.succ) = F (centralUnit i) := by
    change _ = B.equivFun.symm (Pi.single i 1)
    rw [Basis.equivFun_symm_single]
    exact funext (fun j => (hB i j).symm)
  have hPart : omittedLabels S = (A ∪ univ.image q) ∪ univ.image off := by
    change omittedLabels S = Z ∪ univ.image off
    rw [hOff, Finset.union_sdiff_of_subset hZsub]
  have hDisOff : Disjoint (A ∪ univ.image q) (univ.image off) := by
    rw [hOff, Finset.disjoint_left]
    exact fun _ hp hj => (Finset.mem_sdiff.mp hj).2 hp
  have hQTail (i : Fin 4) (j : Fin 3) : pauliFlip (q i) j.succ = 0 :=
    hTail _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q (mem_univ i))) j
  have hActive := nonzero_active q edge hQTail hEdges hNeighbor
  let p (i : Fin 4) : ActiveAxis := ⟨(q i 0).val - 1, by
    have h := (q i 0).isLt
    omega⟩
  have hP (i : Fin 4) : (p i).succ = q i 0 := by
    apply Fin.ext
    have h : 0 < (q i 0).val := Nat.pos_of_ne_zero (fun h => hActive i (Fin.ext h))
    change (q i 0).val - 1 + 1 = (q i 0).val
    omega
  have hPair (i j : Fin 4) : p i ≠ p j ↔ edge i j := by
    rw [← hEdges, tail_pairing_ne_zero_iff _ _ (hQTail i) (hQTail j)]
    rw [← hP i, ← hP j]
    simp
  let z (i : Fin 4) := tail (q i)
  have hInj : Function.Injective (fun i => (p i, z i)) := by
    intro i j h
    apply q.injective
    rw [← tail_diagonal_labels (q i) (hQTail i), ← tail_diagonal_labels (q j) (hQTail j)]
    have hp : p i = p j := congrArg Prod.fst h
    have hz : tail (q i) = tail (q j) := congrArg Prod.snd h
    have ha : q i 0 = q j 0 := by rw [← hP i, ← hP j, hp]
    rw [ha, hz]
  let c (i : Fin 4) := (observableCoordinate H (q i)).re
  have hc (i : Fin 4) : c i ≠ 0 := by
    intro h
    have hNZ := all_fourteen_kernel_coordinates_nonzero hUDP hCard hH hInertia _ (hQ i)
    exact hNZ ((observableCoordinate_ofReal hH.1 _).symm.trans (by simp [c, h]))
  let t (χ : CentralThree) := ∑ a ∈ A, (observableCoordinate H a).re * binaryWalsh (tail a) χ
  let d (χ : CentralThree) := ∑ i, (activeCoordinate p c z χ i)^2
  have hBlock (χ : CentralThree) (a b : Fin 2) :
      H (physicalIndex (a, χ)) (physicalIndex (b, χ)) =
        (t χ : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b +
          ∑ i : Fin 3, (activeCoordinate p c z χ i : ℂ) * singlePauli i.succ a b := by
    rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply, hPart, Finset.sum_union hDisOff,
      Finset.sum_union hDis]
    have hOffZero : (∑ label ∈ univ.image off,
        (((observableCoordinate H label).re : ℂ) • pauliObservable label)
          (physicalIndex (a, χ)) (physicalIndex (b, χ))) = 0 := by
      apply Finset.sum_eq_zero
      intro label hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      have hn : χ ≠ χ + fun j : Fin 3 => pauliFlip (off i) j.succ := by
        rw [hFlip]
        intro he
        have hZero : F (centralUnit i) = 0 := add_left_cancel (he.symm.trans (add_zero χ).symm)
        have hUnit := F.injective (hZero.trans F.map_zero.symm)
        have hAt := congrFun hUnit i
        simp [centralUnit] at hAt
      rw [Matrix.smul_apply, block_entry_zero_of_different_tails _ _ _ _ _ hn, smul_zero]
    rw [hOffZero, add_zero]
    congr 1
    · unfold t
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun label hl => ?_)
      rw [Matrix.smul_apply, block_entry_diagonal_tail _ (hTail _ (Finset.mem_union_left _ hl)),
        hA0 _ hl, singlePauli_identity_entry, Complex.ofReal_mul, smul_eq_mul, mul_assoc]
    · rw [← regroup_four_pauli, Finset.sum_image (fun i _ j _ h => q.injective h)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.smul_apply, block_entry_diagonal_tail _ (hQTail i), hP,
        Complex.ofReal_mul, smul_eq_mul, mul_assoc]
  let colour (χ : CentralThree) := decide (sectorParity (F.symm χ) = 1)
  have hCross : ∀ χ ψ, χ ≠ ψ → colour χ = colour ψ → ∀ a b,
      H (physicalIndex (a, χ)) (physicalIndex (b, ψ)) = 0 := by
    intro χ ψ hn hPar a b
    have hSame : sectorParity (F.symm χ) = sectorParity (F.symm ψ) :=
      (show ∀ x y : ZMod 2, decide (x = 1) = decide (y = 1) → x = y by decide) _ _ hPar
    rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply, hPart]
    apply Finset.sum_eq_zero
    intro label hl
    rcases Finset.mem_union.mp hl with hl | hl
    · have he : ψ ≠ χ + fun i : Fin 3 => pauliFlip label i.succ := by
        rw [show (fun i : Fin 3 => pauliFlip label i.succ) = 0 from funext (hTail _ hl), add_zero]
        exact Ne.symm hn
      rw [Matrix.smul_apply, block_entry_zero_of_different_tails _ _ _ _ _ he, smul_zero]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      have he : ψ ≠ χ + fun j : Fin 3 => pauliFlip (off i) j.succ := by
        rw [hFlip]
        intro h
        have hh := congrArg F.symm h
        rw [F.symm.map_add, F.symm_apply_apply] at hh
        rw [hh, sectorParity_add_unit] at hSame
        exact binary_no_add_one _ hSame
      rw [Matrix.smul_apply, block_entry_zero_of_different_tails _ _ _ _ _ he, smul_zero]
  have hCoupling (χ : CentralThree) : ∃ ψ,
      (H.submatrix (fun a => physicalIndex (a,ψ)) (fun b => physicalIndex (b,χ))).det ≠ 0 := by
    let j : Fin 3 := 0
    let ψ := χ + F (centralUnit j)
    have hV : F (centralUnit j) ≠ 0 := by
      intro h
      have hz := F.injective (h.trans F.map_zero.symm)
      have hh := congrFun hz j
      simp [centralUnit] at hh
    have hNe : ψ ≠ χ := fun h => hV (add_left_cancel (h.trans (add_zero χ).symm))
    have hAdd : ψ + F (centralUnit j) = χ := by
      change (χ + F (centralUnit j)) + F (centralUnit j) = χ
      have hz : F (centralUnit j) + F (centralUnit j) = 0 := by
        funext i
        exact (show ∀ x : ZMod 2, x + x = 0 by decide) _
      rw [add_assoc, hz, add_zero]
    let label := off j
    have hLabel : label ∈ omittedLabels S := by
      rw [hPart]
      exact mem_union_right _ (mem_image_of_mem off (mem_univ j))
    have hEntry (a b : Fin 2) :
        H (physicalIndex (a,ψ)) (physicalIndex (b,χ)) =
          ((observableCoordinate H label).re : ℂ) •
            pauliObservable label (physicalIndex (a,ψ)) (physicalIndex (b,χ)) := by
      conv_lhs => rw [measurementKernel_eq_sum_omitted hH, Matrix.sum_apply]
      rw [Finset.sum_eq_single_of_mem label hLabel]
      · rfl
      · intro k hk hkl
        rw [hPart, Finset.mem_union] at hk
        rcases hk with hk | hk
        · have hz : χ ≠ ψ + fun i : Fin 3 => pauliFlip k i.succ := by
            rw [show (fun i : Fin 3 => pauliFlip k i.succ) = 0 from funext (hTail _ hk), add_zero]
            exact hNe.symm
          rw [Matrix.smul_apply, block_entry_zero_of_different_tails _ _ _ _ _ hz, smul_zero]
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hk
          have hz : χ ≠ ψ + fun l : Fin 3 => pauliFlip (off i) l.succ := by
            rw [hFlip]
            intro he
            have hu := F.injective (add_left_cancel (he.symm.trans hAdd.symm))
            have hij : i = j := by
              by_contra hn
              have hh := congrFun hu i
              simp [centralUnit, Pi.single_eq_of_ne hn] at hh
            exact hkl (congrArg off hij)
          rw [Matrix.smul_apply, block_entry_zero_of_different_tails _ _ _ _ _ hz, smul_zero]
    let d := ∏ i : Fin 3, singlePauli (label i.succ) ((ZMod.finEquiv 2).symm (ψ i))
      ((ZMod.finEquiv 2).symm (χ i))
    let a : Fin 2 := 0
    let b := (ZMod.finEquiv 2).symm (ZMod.finEquiv 2 a + pauliFlip label 0)
    have hMatrixEntry : pauliObservable label (physicalIndex (a,ψ)) (physicalIndex (b,χ)) ≠ 0 := by
      apply (pauliObservable_entry_ne_zero_iff _ _ _).mpr
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · change binaryRegisterEquiv 4 (physicalIndex (b,χ)) 0 =
          binaryRegisterEquiv 4 (physicalIndex (a,ψ)) 0 + pauliFlip label 0
        rw [physicalIndex_head, physicalIndex_head, show ZMod.finEquiv 2 b = _ from
          (ZMod.finEquiv 2).apply_symm_apply _]
      · change binaryRegisterEquiv 4 (physicalIndex (b,χ)) k.succ =
          binaryRegisterEquiv 4 (physicalIndex (a,ψ)) k.succ + pauliFlip label k.succ
        rw [physicalIndex_tail, physicalIndex_tail]
        exact congrFun (hAdd.symm.trans (congrArg (fun w => ψ + w) (hFlip j).symm)) k
    have hD : d ≠ 0 := by
      intro hz
      apply hMatrixEntry
      rw [off_block_entry, show (∏ i : Fin 3, singlePauli (label i.succ)
        ((ZMod.finEquiv 2).symm (ψ i)) ((ZMod.finEquiv 2).symm (χ i))) = d from rfl, hz, mul_zero]
    have hC : (((observableCoordinate H label).re : ℂ)) ≠ 0 := by
      rw [observableCoordinate_ofReal hH.1]
      exact all_fourteen_kernel_coordinates_nonzero hUDP hCard hH hInertia _ hLabel
    have hBlock : H.submatrix (fun a => physicalIndex (a,ψ)) (fun b => physicalIndex (b,χ)) =
        (((observableCoordinate H label).re : ℂ) * d) • Matrix.of (singlePauli (label 0)) := by
      ext a b
      rw [Matrix.submatrix_apply, hEntry, off_block_entry, Matrix.smul_apply, Matrix.of_apply]
      change ((observableCoordinate H label).re : ℂ) * (singlePauli (label 0) a b * d) =
        ((observableCoordinate H label).re : ℂ) * d * singlePauli (label 0) a b
      ring
    refine ⟨ψ, ?_⟩
    rw [hBlock, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hC hD)) (single_pauli_det_ne_zero _)
  let r (χ : CentralThree) := Real.sqrt (d χ)
  obtain ⟨R, hR, hMax, hMass⟩ := hRadius p c z hPair hInj hc
  have hB' (χ : CentralThree) := two_matrix_trace_det
    (H.submatrix (fun a => physicalIndex (a, χ)) (fun a => physicalIndex (a, χ)))
    (t χ) (activeCoordinate p c z χ) (hBlock χ)
  have hDet (χ : CentralThree) : (H.submatrix (fun a => physicalIndex (a, χ))
      (fun a => physicalIndex (a, χ))).det.re = (t χ)^2 - (r χ)^2 := by
    rw [(hB' χ).2, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact CubeMass.two_colour_blocks_not_one_positive_with_couplings physicalIndex colour H hH.1 hH.2.1
    hCross hCoupling t r R hR (fun χ => Real.sqrt_nonneg _) hMax hMass
    (fun χ => (hB' χ).1) hDet hInertia

theorem diamond_radius_bound : FourBlockRadiusBound DiamondEdge := by
  classical
  intro p c z hPair hInj hc
  have h01 : p 0 = p 1 := by
    have h : ¬ DiamondEdge 0 1 := by unfold DiamondEdge; decide
    exact not_not.mp (fun hn => h ((hPair 0 1).mp hn))
  have h02 := (hPair 0 2).mpr (by unfold DiamondEdge; decide)
  have h03 := (hPair 0 3).mpr (by unfold DiamondEdge; decide)
  have h23 := (hPair 2 3).mpr (by unfold DiamondEdge; decide)
  have hz : z 0 ≠ z 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hInj (Prod.ext h01 h))
  obtain ⟨R, hR, hPos, hMax, hMost⟩ := diamond_four_term_radius p c z h01 h02 h03 h23 hz (hc 2)
  let I := univ.filter fun χ : CentralThree => ∑ a, (activeCoordinate p c z χ a)^2 = R
  refine ⟨Real.sqrt R, Real.sqrt_pos.mpr hR, fun χ => Real.sqrt_le_sqrt (hMax χ), ?_⟩
  have hSum : (∑ χ ∈ I, Real.sqrt (∑ a, (activeCoordinate p c z χ a)^2)) = I.card * Real.sqrt R := by
    rw [Finset.sum_congr rfl (fun χ hχ => congrArg Real.sqrt (Finset.mem_filter.mp hχ).2),
      sum_const, nsmul_eq_mul]
  calc
    4 * Real.sqrt R ≤ I.card * Real.sqrt R :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hMost) (Real.sqrt_nonneg _)
    _ = (∑ χ ∈ I, Real.sqrt (∑ a, (activeCoordinate p c z χ a)^2)) := hSum.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.sqrt_nonneg _)

/-- The aligned diamond geometry admits no one-positive kernel witness. -/
theorem aligned_diamond_not_one_positive {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hCard : (omittedLabels S).card = 14)
    (hRank : (omittedCommutationMatrix S).rank = 8)
    {H : RegisterMatrix 4} (hH : InMeasurementKernel S H)
    (A : Finset (PauliLabel 4)) (q : Fin 4 ↪ PauliLabel 4)
    (hA : A ⊆ omittedLabels S) (hQ : ∀ i, q i ∈ omittedLabels S)
    (hAc : A.card = 7) (hDis : Disjoint A (univ.image q))
    (hA0 : ∀ p ∈ A, p 0 = 0)
    (hTail : ∀ p ∈ A ∪ univ.image q, ∀ i : Fin 3, pauliFlip p i.succ = 0)
    (hEdges : ∀ i j, commutationPairing (q i) (q j) ≠ 0 ↔ DiamondEdge i j) :
    positiveCount hH.1 ≠ 1 :=
  aligned_four_not_one_positive hUDP hCard hRank hH A q hA hQ hAc hDis hA0 hTail
    DiamondEdge hEdges (by unfold DiamondEdge; decide) diamond_radius_bound

end FourteenDiamond
end PauliTomography

#print axioms PauliTomography.FourteenDiamond.aligned_diamond_not_one_positive
