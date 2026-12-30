import PhysicalWalshBlocks
import TwoOrthogonalBlocks

open Matrix
open scoped ComplexOrder

namespace PauliTomography

/-- A physical register with a positive block at the zero central index
and a negative block at one distinct central index. -/
noncomputable def twoPhysicalBlocks (χ : CentralTwo) (P Q : RegisterMatrix 2) :
    RegisterMatrix 4 :=
  (Matrix.blockDiagonal (fun ψ => if ψ = 0 then P else if ψ = χ then -Q else 0)).submatrix
    blockIndexEquiv.symm blockIndexEquiv.symm

private abbrev PhysicalIndex := QubitIndex 2 × CentralTwo

private def columnIndex (χ : CentralTwo) (i : QubitIndex 2) : PhysicalIndex := (i,χ)

private noncomputable def embedding (χ : CentralTwo) : Matrix PhysicalIndex (QubitIndex 2) ℂ :=
  (1 : Matrix PhysicalIndex PhysicalIndex ℂ).submatrix id (columnIndex χ)

private theorem embedding_adjoint (χ : CentralTwo) :
    (embedding χ)ᴴ = (1 : Matrix PhysicalIndex PhysicalIndex ℂ).submatrix (columnIndex χ) id := by
  ext i a
  simp only [embedding, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  by_cases h : a = columnIndex χ i
  · simp [h]
  · simp [h, Ne.symm h]

private theorem embedding_orthogonality (χ ψ : CentralTwo) :
    (embedding χ)ᴴ * embedding ψ =
      (1 : Matrix PhysicalIndex PhysicalIndex ℂ).submatrix (columnIndex χ) (columnIndex ψ) := by
  rw [embedding_adjoint, embedding]
  change (1 : Matrix PhysicalIndex PhysicalIndex ℂ).submatrix (columnIndex χ) (Equiv.refl _) *
    (1 : Matrix PhysicalIndex PhysicalIndex ℂ).submatrix (Equiv.refl _) (columnIndex ψ) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]

private theorem embedding_isometry (χ : CentralTwo) : (embedding χ)ᴴ * embedding χ = 1 := by
  rw [embedding_orthogonality]
  ext i j
  simp [Matrix.one_apply, columnIndex]

private theorem embedding_disjoint {χ ψ : CentralTwo} (h : χ ≠ ψ) :
    (embedding χ)ᴴ * embedding ψ = 0 := by
  rw [embedding_orthogonality]
  ext i j
  simp [Matrix.one_apply, columnIndex, h]

private theorem embedding_lift (χ : CentralTwo) (A : RegisterMatrix 2) :
    embedding χ * A * (embedding χ)ᴴ =
      Matrix.blockDiagonal (fun ψ => if ψ = χ then A else 0) := by
  classical
  ext ⟨i,ψ⟩ ⟨j,θ⟩
  have hleft (k : QubitIndex 2) :
      (embedding χ * A) (i,ψ) k = if ψ = χ then A i k else 0 := by
    by_cases hp : ψ = χ
    · subst ψ
      simp [embedding, columnIndex, Matrix.mul_apply, Matrix.one_apply]
    · simp [embedding, columnIndex, Matrix.mul_apply, Matrix.one_apply, hp]
  rw [Matrix.mul_apply, Matrix.blockDiagonal_apply', embedding_adjoint]
  simp_rw [hleft]
  by_cases hp : ψ = χ
  · by_cases ht : θ = χ
    · subst ψ
      subst θ
      simp [columnIndex, Matrix.one_apply]
    · simp [columnIndex, Matrix.one_apply, hp, Ne.symm ht]
  · simp [hp]

/-- A single physical block preserves the active matrix rank and trace. -/
theorem singlePhysicalBlock_rank_trace (χ : CentralTwo) (A : RegisterMatrix 2) :
    let H := (Matrix.blockDiagonal (fun ψ => if ψ = χ then A else 0)).submatrix
      blockIndexEquiv.symm blockIndexEquiv.symm
    H.rank = A.rank ∧ H.trace = A.trace := by
  classical
  let E := embedding χ
  let K := E * A * Eᴴ
  have hE : Eᴴ * E = 1 := embedding_isometry χ
  have hK : K = Matrix.blockDiagonal (fun ψ => if ψ = χ then A else 0) := embedding_lift χ A
  have hc : Eᴴ * K * E = A := by
    calc
      _ = (Eᴴ * E) * A * (Eᴴ * E) := by unfold K; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, Matrix.one_mul, Matrix.mul_one]
  have hr : K.rank = A.rank := by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [← hc]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have htr : K.trace = A.trace := by
    unfold K
    rw [Matrix.trace_mul_cycle, hE, Matrix.one_mul]
  dsimp
  rw [← hK, Matrix.rank_submatrix, hr]
  exact ⟨rfl, (Equiv.sum_comp blockIndexEquiv.symm (fun i => K i i)).trans htr⟩

/-- The physical register subtraction has the rank and trace obtained
from the two orthogonal rank-one blocks. -/
theorem twoPhysicalBlocks_rank_two (χ : CentralTwo) (hχ : χ ≠ 0)
    (P Q : RegisterMatrix 2) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hrP : P.rank = 1) (hrQ : Q.rank = 1) (ht : P.trace = Q.trace) :
    (twoPhysicalBlocks χ P Q).IsHermitian ∧ (twoPhysicalBlocks χ P Q).trace = 0 ∧
      (twoPhysicalBlocks χ P Q).rank = 2 := by
  classical
  let H := embedding 0 * P * (embedding 0)ᴴ - embedding χ * Q * (embedding χ)ᴴ
  have hH := rank_two_of_orthogonal_blocks (embedding 0) (embedding χ)
    (embedding_isometry 0) (embedding_isometry χ) (embedding_disjoint (Ne.symm hχ))
    P Q hP hQ hrP hrQ ht
  have hblock : H = Matrix.blockDiagonal (fun ψ => if ψ = 0 then P else if ψ = χ then -Q else 0) := by
    unfold H
    rw [embedding_lift, embedding_lift, ← Matrix.blockDiagonal_sub]
    congr 1
    funext ψ
    by_cases hψ : ψ = 0
    · subst ψ
      simp [Pi.sub_apply, Ne.symm hχ]
    · by_cases heq : ψ = χ
      · subst ψ
        simp [Pi.sub_apply, hχ]
      · simp [Pi.sub_apply, hψ, heq]
  have hphys : twoPhysicalBlocks χ P Q =
      H.submatrix blockIndexEquiv.symm blockIndexEquiv.symm := by rw [hblock]; rfl
  rcases hH with ⟨hherm,htrace,hrank⟩
  rw [hphys]
  exact ⟨hherm.submatrix _, (Equiv.sum_comp blockIndexEquiv.symm (fun i => H i i)).trans htrace,
    (Matrix.rank_submatrix _ _ _).trans hrank⟩

end PauliTomography

#print axioms PauliTomography.twoPhysicalBlocks_rank_two
