import BlockDiagonalInertia
import SpectralSquareRigidity
import FrozenPauliProduct

open Matrix Finset

namespace PauliTomography

private def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def activeX : PauliLabel 1 := fun _ => 1

private def activeZ : PauliLabel 1 := fun _ => 3

private noncomputable def affineBlock (a b c d e : ℝ) (i j : Fin 2) : RegisterMatrix 1 :=
  ((sign i * c : ℝ) : ℂ) • 1 +
    ((a + sign i * d + sign j * e : ℝ) : ℂ) • pauliObservable activeX +
    (b : ℂ) • pauliObservable activeZ

private theorem affineBlock_hermitian (a b c d e : ℝ) (i j : Fin 2) :
    (affineBlock a b c d e i j).IsHermitian := by
  change (affineBlock a b c d e i j)ᴴ = _
  simp [affineBlock,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    (observable_isHermitian activeX).eq,(observable_isHermitian activeZ).eq]

private theorem trace_active_observable (p : PauliLabel 1) (hp : p ≠ 0) :
    (pauliObservable p).trace = 0 := by
  have h := pauliTraceOrthogonal 1 (0 : PauliLabel 1) p
  rwa [show pauliObservable (0 : PauliLabel 1) = 1 from pauliObservable_identity,
    Matrix.one_mul,ite_eq_right hp.symm] at h

private theorem affineBlock_trace (a b c d e : ℝ) (i j : Fin 2) :
    (affineBlock a b c d e i j).trace.re = 2 * sign i * c := by
  have hX : activeX ≠ 0 := by decide
  have hZ : activeZ ≠ 0 := by decide
  simp [affineBlock,Matrix.trace_add,Matrix.trace_smul,
    trace_active_observable _ hX,trace_active_observable _ hZ,Fintype.card_pi]
  ring

private theorem affineBlock_x_of_zero (a b c d e : ℝ) (i j : Fin 2)
    (h : affineBlock a b c d e i j = 0) : a + sign i * d + sign j * e = 0 := by
  have h' := congrArg (fun M : RegisterMatrix 1 => (M (fun _ => 0) (fun _ => 1)).re) h
  have hne : (fun _ : Fin 1 => (0 : Fin 2)) ≠ fun _ => 1 := by decide
  simpa [affineBlock,activeX,activeZ,pauliObservable,singlePauli,Matrix.one_apply,Fin.prod_univ_one,hne]
    using h'

private theorem affineBlock_z_of_zero (a b d e : ℝ) (i j : Fin 2)
    (h : affineBlock a b 0 d e i j = 0) : b = 0 := by
  have h' := congrArg (fun M : RegisterMatrix 1 => (M (fun _ => 0) (fun _ => 0)).re) h
  simpa [affineBlock,activeX,activeZ,pauliObservable,singlePauli,Fin.prod_univ_one] using h'

private theorem zero_affineBlock_of_trace_and_inertia (a b d e : ℝ) (i j : Fin 2)
    (h : positiveCount (affineBlock_hermitian a b 0 d e i j) = 0) :
    affineBlock a b 0 d e i j = 0 := by
  by_contra hn
  have ht : (affineBlock a b 0 d e i j).trace = 0 := by
    have hX : activeX ≠ 0 := by decide
    have hZ : activeZ ≠ 0 := by decide
    simp [affineBlock,Matrix.trace_add,Matrix.trace_smul,
      trace_active_observable _ hX,trace_active_observable _ hZ]
  have hp := (positive_negative_counts_pos (affineBlock_hermitian a b 0 d e i j) ht hn).1
  omega

private theorem local_positive_of_positive_trace (a b c d e : ℝ) (i j : Fin 2)
    (h : 0 < sign i * c) : 0 < positiveCount (affineBlock_hermitian a b c d e i j) := by
  by_contra! hn
  have hNon (k : QubitIndex 1) : (affineBlock_hermitian a b c d e i j).eigenvalues k ≤ 0 := by
    by_contra! hp
    have hcount := Fintype.card_pos_iff.mpr
      (show Nonempty {k // 0 < (affineBlock_hermitian a b c d e i j).eigenvalues k} from ⟨⟨k,hp⟩⟩)
    exact (not_lt_of_ge hn) hcount
  have hsum := Finset.sum_nonpos (fun k (_ : k ∈ univ) => hNon k)
  rw [← trace_re_eq_eigenvalue_sum,affineBlock_trace] at hsum
  linarith

private def pairIndex : Fin 2 × Fin 2 ≃ QubitIndex 2 where
  toFun x := ![x.1,x.2]
  invFun f := (f 0,f 1)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private def affineIndex : QubitIndex 1 × (Fin 2 × Fin 2) ≃ QubitIndex 3 :=
  (Equiv.prodCongr (Equiv.refl _) pairIndex).trans (Fin.appendEquiv 1 2)

private def activeCentralLabel3 (p : PauliLabel 1) (z w : Fin 2) : PauliLabel 3 :=
  Fin.append p (![if z = 0 then 0 else 3,if w = 0 then 0 else 3] : PauliLabel 2)

private theorem central_sign_entry (z i j : Fin 2) :
    singlePauli (if z = 0 then 0 else 3) i j =
      if i = j then (if z = 0 then 1 else (sign i : ℂ)) else 0 := by
  fin_cases z <;> fin_cases i <;> fin_cases j <;> norm_num [singlePauli,sign]

private theorem observable_at_affineIndex (p : PauliLabel 1) (z w i j k l : Fin 2)
    (u v : QubitIndex 1) :
    pauliObservable (activeCentralLabel3 p z w) (affineIndex (u,i,j)) (affineIndex (v,k,l)) =
      if (i,j) = (k,l) then (if z = 0 then 1 else (sign i : ℂ)) *
        (if w = 0 then 1 else (sign j : ℂ)) * pauliObservable p u v else 0 := by
  change (∏ a : Fin (1+2), singlePauli (activeCentralLabel3 p z w a)
    (Fin.append u (![i,j] : QubitIndex 2) a) (Fin.append v (![k,l] : QubitIndex 2) a)) = _
  rw [Fin.prod_univ_add]
  simp only [activeCentralLabel3,Fin.append_left,Fin.append_right,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,central_sign_entry]
  change pauliObservable p u v * ((if i = k then _ else 0) * (if j = l then _ else 0)) = _
  by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> simp [h₁,h₂,Prod.mk.injEq,mul_comm]

private theorem activeCentralLabel3_words :
    activeCentralLabel3 activeX 0 0 = ![1,0,0] ∧
    activeCentralLabel3 activeZ 0 0 = ![3,0,0] ∧
    activeCentralLabel3 0 1 0 = ![0,3,0] ∧
    activeCentralLabel3 activeX 1 0 = ![1,3,0] ∧
    activeCentralLabel3 activeX 0 1 = ![1,0,3] := by decide

/-- Four two-dimensional Hermitian blocks with traces depending on the
first bit and with the stated affine coefficients cannot have total
positive inertia one. -/
theorem affine_four_blocks_not_one_positive
    (a b c d e : ℝ) :
    (∑ x : Fin 2 × Fin 2, positiveCount (affineBlock_hermitian a b c d e x.1 x.2)) ≠ 1 := by
  classical
  intro hsum
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at hsum
  have hc : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have hp (j : Fin 2) : 0 < positiveCount (affineBlock_hermitian a b c d e 1 j) :=
        local_positive_of_positive_trace a b c d e 1 j (by simpa [sign] using h)
      have h0 := hp 0
      have h1 := hp 1
      omega
    · exact h
    · have hp (j : Fin 2) : 0 < positiveCount (affineBlock_hermitian a b c d e 0 j) :=
        local_positive_of_positive_trace a b c d e 0 j (by simpa [sign] using h)
      have h0 := hp 0
      have h1 := hp 1
      omega
  subst c
  let n (i j : Fin 2) := positiveCount (affineBlock_hermitian a b 0 d e i j)
  change n 0 0 + n 0 1 + (n 1 0 + n 1 1) = 1 at hsum
  have hz (i j : Fin 2) (h : n i j = 0) : a + sign i * d + sign j * e = 0 ∧ b = 0 := by
    have hM := zero_affineBlock_of_trace_and_inertia a b d e i j h
    exact ⟨affineBlock_x_of_zero a b 0 d e i j hM,affineBlock_z_of_zero a b d e i j hM⟩
  have hn : n 0 0 = 0 ∧ n 0 1 = 0 ∧ n 1 0 = 0 ∨
      n 0 0 = 0 ∧ n 0 1 = 0 ∧ n 1 1 = 0 ∨
      n 0 0 = 0 ∧ n 1 0 = 0 ∧ n 1 1 = 0 ∨
      n 0 1 = 0 ∧ n 1 0 = 0 ∧ n 1 1 = 0 := by omega
  have hzero : a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 := by
    rcases hn with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · obtain ⟨ha,hb⟩ := hz 0 0 h₁
      have hd := (hz 0 1 h₂).1
      have he := (hz 1 0 h₃).1
      norm_num [sign] at ha hd he
      exact ⟨by linarith,hb,by linarith,by linarith⟩
    · obtain ⟨ha,hb⟩ := hz 0 0 h₁
      have hd := (hz 0 1 h₂).1
      have he := (hz 1 1 h₃).1
      norm_num [sign] at ha hd he
      exact ⟨by linarith,hb,by linarith,by linarith⟩
    · obtain ⟨ha,hb⟩ := hz 0 0 h₁
      have hd := (hz 1 0 h₂).1
      have he := (hz 1 1 h₃).1
      norm_num [sign] at ha hd he
      exact ⟨by linarith,hb,by linarith,by linarith⟩
    · obtain ⟨ha,hb⟩ := hz 0 1 h₁
      have hd := (hz 1 0 h₂).1
      have he := (hz 1 1 h₃).1
      norm_num [sign] at ha hd he
      exact ⟨by linarith,hb,by linarith,by linarith⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hzero
  have h0 (i j : Fin 2) : n i j = 0 := by
    have hm : affineBlock 0 0 0 0 0 i j = 0 := by simp [affineBlock]
    have hE := (affineBlock_hermitian 0 0 0 0 0 i j).eigenvalues_eq_zero_iff.mpr hm
    unfold n positiveCount
    exact Fintype.card_eq_zero_iff.mpr
      ⟨fun i => lt_irrefl (0 : ℝ) (by simpa only [congrFun hE i.val,Pi.zero_apply] using i.property)⟩
  simp only [h0,Nat.add_zero] at hsum
  omega

/-- The realized Pauli combination with one trace coordinate and two
independent affine X coordinates cannot be one-positive. -/
theorem affine_three_qubit_pauli_sum_not_one_positive
    (a b c d e : ℝ) {K : RegisterMatrix 3} (hK : K.IsHermitian)
    (hEq : K = (a : ℂ) • pauliObservable ![1,0,0] +
      (b : ℂ) • pauliObservable ![3,0,0] + (c : ℂ) • pauliObservable ![0,3,0] +
      (d : ℂ) • pauliObservable ![1,3,0] + (e : ℂ) • pauliObservable ![1,0,3]) :
    positiveCount hK ≠ 1 := by
  classical
  let B (ij : Fin 2 × Fin 2) := affineBlock a b c d e ij.1 ij.2
  have hB (ij : Fin 2 × Fin 2) : (B ij).IsHermitian := affineBlock_hermitian a b c d e ij.1 ij.2
  let M := (Matrix.blockDiagonal B).submatrix affineIndex.symm affineIndex.symm
  have hKM : K = M := by
    rcases activeCentralLabel3_words with ⟨h₁,h₂,h₃,h₄,h₅⟩
    rw [← h₁,← h₂,← h₃,← h₄,← h₅] at hEq
    ext i j
    obtain ⟨⟨u,z,w⟩,rfl⟩ := affineIndex.surjective i
    obtain ⟨⟨v,k,l⟩,rfl⟩ := affineIndex.surjective j
    rw [hEq]
    simp only [M,Matrix.add_apply,Matrix.smul_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Matrix.blockDiagonal_apply',observable_at_affineIndex, smul_eq_mul]
    by_cases h : (z,w) = (k,l)
    · have hz := congrArg Prod.fst h
      have hw := congrArg Prod.snd h
      change z = k at hz
      change w = l at hw
      subst k; subst l
      simp only [ite_true,B,affineBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        show (1 : Fin 2) ≠ 0 by decide,ite_false,
        show pauliObservable (0 : PauliLabel 1) = 1 from pauliObservable_identity,
        Complex.ofReal_mul,Complex.ofReal_add,mul_one,one_mul]
      ring
    · simp [h]
  let hM := hKM ▸ hK
  have htransport {P Q : RegisterMatrix 3} (he : P = Q) (hP : P.IsHermitian)
      (hQ : Q.IsHermitian) : positiveCount hP = positiveCount hQ := by subst Q; rfl
  have hpos := htransport hKM hK hM
  have hsum := positiveCount_reindexed_blockDiagonal affineIndex B hB hM
  intro h
  apply affine_four_blocks_not_one_positive a b c d e
  exact hsum.symm.trans (hpos.symm.trans h)

end PauliTomography

#print axioms PauliTomography.affine_four_blocks_not_one_positive
#print axioms PauliTomography.affine_three_qubit_pauli_sum_not_one_positive
