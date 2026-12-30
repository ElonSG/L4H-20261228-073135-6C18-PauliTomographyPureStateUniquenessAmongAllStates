import RankEightAlign
import RankEightCube

open Matrix Finset

namespace PauliTomography

def binaryRegisterEquiv (n : ℕ) : QubitIndex n ≃ CentralBits n :=
  Equiv.piCongrRight (fun _ => (ZMod.finEquiv 2).toEquiv)

def pauliFlip {n : ℕ} (q : PauliLabel n) : CentralBits n := fun i => (letterBinary (q i)).1

def pauliPhase {n : ℕ} (q : PauliLabel n) : CentralBits n := fun i => (letterBinary (q i)).2

def binaryFlipLinear (n m : ℕ) (indices : Fin m ↪ Fin n) :
    BinaryPauli n →ₗ[ZMod 2] CentralBits m where
  toFun p i := (p (indices i)).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem binaryFlipLinear_surjective (n m : ℕ) (indices : Fin m ↪ Fin n) :
    Function.Surjective (binaryFlipLinear n m indices) := by
  classical
  intro x
  let v (i : Fin n) : ZMod 2 × ZMod 2 := if h : ∃ a, indices a = i then (x h.choose,0) else 0
  refine ⟨v,?_⟩
  funext i
  have h : ∃ a, indices a = indices i := ⟨i,rfl⟩
  change (v (indices i)).1 = x i
  unfold v
  rw [dite_eq_left h]
  exact congrArg x (indices.injective h.choose_spec)

theorem binaryFlipLinear_pauli (n m : ℕ) (indices : Fin m ↪ Fin n) (q : PauliLabel n) :
    binaryFlipLinear n m indices (frozenBinaryEquiv n q) = fun i => pauliFlip q (indices i) := rfl

private theorem singlePauli_ne_zero_iff (p : Fin 4) (i j : Fin 2) :
    singlePauli p i j ≠ 0 ↔ ZMod.finEquiv 2 j = ZMod.finEquiv 2 i + (letterBinary p).1 := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [singlePauli,letterBinary]
  all_goals decide

theorem pauliObservable_entry_ne_zero_iff {n : ℕ} (q : PauliLabel n) (i j : QubitIndex n) :
    pauliObservable q i j ≠ 0 ↔ binaryRegisterEquiv n j = binaryRegisterEquiv n i + pauliFlip q := by
  change (∏ k, singlePauli (q k) (i k) (j k)) ≠ 0 ↔ _
  rw [Finset.prod_ne_zero_iff]
  simp only [mem_univ,true_implies,singlePauli_ne_zero_iff]
  exact ⟨fun h => funext h,fun h k => congrFun h k⟩

theorem binaryWalsh_eq_dot {n : ℕ} (w x : CentralBits n) :
    binaryWalsh w x = bitSign (∑ i, w i * x i) := by
  classical
  have hAdd : ∀ a b : ZMod 2, bitSign (a+b) = bitSign a * bitSign b := by
    intro a b
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
      rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b with rfl | rfl <;>
      norm_num [bitSign,show (1 : ZMod 2) ≠ 0 by decide]
    decide
  unfold binaryWalsh
  generalize h : (univ : Finset (Fin n)) = T
  clear h
  induction T using Finset.induction_on with
  | empty => simp [bitSign]
  | insert i T hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,hAdd,ih]

private theorem singlePauli_diagonal_of_no_flip (p : Fin 4) (x : Fin 2)
    (h : (letterBinary p).1 = 0) :
    singlePauli p x x = (bitSign ((letterBinary p).2 * ZMod.finEquiv 2 x) : ℂ) := by
  fin_cases p <;> (try contradiction) <;> fin_cases x <;>
    norm_num [singlePauli,letterBinary,bitSign] at h ⊢

theorem pauliObservable_diagonal_of_no_flip {n : ℕ} (q : PauliLabel n) (i : QubitIndex n)
    (h : pauliFlip q = 0) :
    pauliObservable q i i = (binaryWalsh (pauliPhase q) (binaryRegisterEquiv n i) : ℂ) := by
  change (∏ k, singlePauli (q k) (i k) (i k)) = _
  rw [binaryWalsh,Complex.ofReal_prod]
  exact Finset.prod_congr rfl (fun k _ => singlePauli_diagonal_of_no_flip _ _ (congrFun h k))

theorem pauliObservable_diagonal_eq_zero_of_flip {n : ℕ} (q : PauliLabel n) (i : QubitIndex n)
    (h : pauliFlip q ≠ 0) : pauliObservable q i i = 0 := by
  by_contra hn
  have hz := (pauliObservable_entry_ne_zero_iff q i i).mp hn
  exact h (add_left_cancel (hz.symm.trans (add_zero _).symm))

/-- For a physical Pauli with zero flip, the phase determines the full
label. -/
theorem phase_inj_of_no_flip {n : ℕ} (p q : PauliLabel n)
    (hp : pauliFlip p = 0) (hq : pauliFlip q = 0) (h : pauliPhase p = pauliPhase q) : p = q := by
  funext i
  apply letterBinary.injective
  exact Prod.ext ((congrFun hp i).trans (congrFun hq i).symm) (congrFun h i)

def diagonalPauli {n : ℕ} (d : CentralBits n) : PauliLabel n := fun i => (letterBinary.symm (0,d i))

theorem diagonalPauli_flip {n : ℕ} (d : CentralBits n) : pauliFlip (diagonalPauli d) = 0 := by
  funext i
  change (letterBinary (letterBinary.symm (0,d i))).1 = 0
  rw [Equiv.apply_symm_apply]

theorem diagonalPauli_phase {n : ℕ} (d : CentralBits n) : pauliPhase (diagonalPauli d) = d := by
  funext i
  change (letterBinary (letterBinary.symm (0,d i))).2 = d i
  rw [Equiv.apply_symm_apply]

theorem diagonalPauli_zero {n : ℕ} : diagonalPauli (0 : CentralBits n) = 0 := rfl

theorem diagonalPauli_injective {n : ℕ} : Function.Injective (diagonalPauli (n := n)) := by
  intro a b h
  rw [← diagonalPauli_phase a,← diagonalPauli_phase b,h]

theorem diagonalPauli_of_flip_zero {n : ℕ} (p : PauliLabel n) (h : pauliFlip p = 0) :
    diagonalPauli (pauliPhase p) = p :=
  phase_inj_of_no_flip _ _ (diagonalPauli_flip _) h (diagonalPauli_phase _)

theorem commutation_diagonalPauli {n : ℕ} (p : PauliLabel n) (d : CentralBits n) :
    commutationPairing p (diagonalPauli d) = ∑ i, pauliFlip p i * d i := by
  rw [commutationPairing_eq_binary]
  unfold frozenBinaryPairing
  exact Finset.sum_congr rfl (fun i _ => by
    change (pauliFlip p i * pauliPhase (diagonalPauli d) i +
      pauliPhase p i * pauliFlip (diagonalPauli d) i) = _
    rw [diagonalPauli_flip,diagonalPauli_phase,Pi.zero_apply,mul_zero,add_zero])

theorem diagonalPauli_trace_mul {n : ℕ} (H : RegisterMatrix n) (d : CentralBits n) :
    (pauliObservable (diagonalPauli d) * H).trace =
      ∑ i, (binaryWalsh d (binaryRegisterEquiv n i) : ℂ) * H i i := by
  classical
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, pauliObservable (diagonalPauli d) i j * H j i) = _
  rw [Finset.sum_eq_single i]
  · rw [pauliObservable_diagonal_of_no_flip _ _ (diagonalPauli_flip _),diagonalPauli_phase]
  · intro j _ hj
    have hz : pauliObservable (diagonalPauli d) i j = 0 := by
      by_contra h
      have he := (pauliObservable_entry_ne_zero_iff _ _ _).mp h
      rw [diagonalPauli_flip,add_zero] at he
      exact hj ((binaryRegisterEquiv n).injective he)
    rw [hz,zero_mul]
  · simp

/-- If only m omitted labels have nonzero shift onto m coordinates at
full commutation rank, their shifts form a basis. -/
theorem rank_eight_complement_flips_basis {S : Set (PauliLabel 4)} {m : ℕ}
    (hRank : (omittedCommutationMatrix S).rank = 8) (indices : Fin m ↪ Fin 4)
    (A : Finset (PauliLabel 4))
    (hZero : ∀ q ∈ A, ∀ i, pauliFlip q (indices i) = 0)
    (hcard : ((omittedLabels S) \ A).card = m) :
    ∃ q : Fin m ↪ PauliLabel 4, ∃ B : Module.Basis (Fin m) (ZMod 2) (CentralBits m),
      (univ.image q) = omittedLabels S \ A ∧ ∀ i j, B i j = pauliFlip (q i) (indices j) := by
  classical
  let J := omittedLabels S \ A
  let E : Fin m ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans hcard)).symm
  let q := E.toEmbedding.trans (Function.Embedding.subtype fun q => q ∈ J)
  let L := binaryFlipLinear 4 m indices
  let b (i : Fin m) := L (frozenBinaryEquiv 4 (q i))
  have hq : univ.image q = J := by
    ext p
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (E i).property
    · intro h
      exact Finset.mem_image.mpr ⟨E.symm ⟨p,h⟩,mem_univ _,congrArg Subtype.val (E.apply_symm_apply _)⟩
  have hRange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr (binaryFlipLinear_surjective 4 m indices)
  have hMap : (omittedBinarySpan S).map L = ⊤ := by
    rw [rank_eight_omitted_span_top hRank,Submodule.map_top,hRange]
  have hSpan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range b) := by
    rw [← hMap,omittedBinarySpan,Submodule.map_span,← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro p ⟨v,rfl⟩
    change L (frozenBinaryEquiv 4 v.val) ∈ _
    by_cases hv : v.val ∈ A
    · have he : L (frozenBinaryEquiv 4 v.val) = 0 := funext (hZero _ hv)
      rw [he]; exact Submodule.zero_mem _
    · have hm : v.val ∈ J := Finset.mem_sdiff.mpr ⟨v.property,hv⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hq.symm ▸ hm)
      rw [← hi]
      exact Submodule.subset_span ⟨i,rfl⟩
  let B := basisOfTopLeSpanOfCardEqFinrank b hSpan (by rw [Fintype.card_fin,Module.finrank_pi,Fintype.card_fin])
  refine ⟨q,B,hq,fun i j => ?_⟩
  have hB : B i = b i := by simp [B]
  rw [hB]
  rfl

end PauliTomography

#print axioms PauliTomography.pauliObservable_entry_ne_zero_iff
#print axioms PauliTomography.diagonalPauli_trace_mul
#print axioms PauliTomography.rank_eight_complement_flips_basis
