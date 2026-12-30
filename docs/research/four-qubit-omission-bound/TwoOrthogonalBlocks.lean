import KernelSpectrum

open Matrix
open scoped ComplexOrder

namespace PauliTomography

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem lifted_rank_one (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1)
    (P : Matrix ι ι ℂ) (hP : P.rank = 1) :
    (E * P * Eᴴ).rank = 1 := by
  have hcompress : Eᴴ * (E * P * Eᴴ) * E = P := by
    simp only [Matrix.mul_assoc]
    calc
      _ = (Eᴴ * E) * P * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hE, Matrix.one_mul, Matrix.mul_one]
  apply le_antisymm
  · calc
      _ ≤ (E * P).rank := rank_mul_le_left _ _
      _ ≤ P.rank := rank_mul_le_right _ _
      _ = 1 := hP
  · calc
      1 = P.rank := hP.symm
      _ = (Eᴴ * (E * P * Eᴴ) * E).rank := by rw [hcompress]
      _ ≤ (Eᴴ * (E * P * Eᴴ)).rank := rank_mul_le_left _ _
      _ ≤ (E * P * Eᴴ).rank := rank_mul_le_right _ _

/-- Equal-trace positive rank-one blocks on orthogonal subspaces give a
traceless Hermitian matrix of rank two when subtracted. -/
theorem rank_two_of_orthogonal_blocks
    (E F : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1)
    (hEF : Eᴴ * F = 0) (P Q : Matrix ι ι ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hrP : P.rank = 1) (hrQ : Q.rank = 1)
    (ht : P.trace = Q.trace) :
    let H := E * P * Eᴴ - F * Q * Fᴴ
    H.IsHermitian ∧ H.trace = 0 ∧ H.rank = 2 := by
  let A := E * P * Eᴴ
  let B := F * Q * Fᴴ
  have hA : A.PosSemidef := hP.mul_mul_conjTranspose_same E
  have hB : B.PosSemidef := hQ.mul_mul_conjTranspose_same F
  have hrA : A.rank = 1 := lifted_rank_one E hE P hrP
  have hrB : B.rank = 1 := lifted_rank_one F hF Q hrQ
  have htrA : A.trace = P.trace := by
    unfold A
    rw [trace_mul_cycle, hE, Matrix.one_mul]
  have htrB : B.trace = Q.trace := by
    unfold B
    rw [trace_mul_cycle, hF, Matrix.one_mul]
  have htr : (A - B).trace = 0 := by rw [trace_sub, htrA, htrB, ht, sub_self]
  have hne : A - B ≠ 0 := by
    intro h
    have hc : Eᴴ * A * E = P := by
      unfold A
      calc
        _ = (Eᴴ * E) * P * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
        _ = P := by simp [hE]
    have hzero : Eᴴ * B * E = 0 := by
      unfold B
      calc
        _ = (Eᴴ * F) * Q * (Fᴴ * E) := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [hEF]
    have hz : P = 0 := hc.symm.trans (by rw [sub_eq_zero.mp h, hzero])
    rw [hz, rank_zero] at hrP
    omega
  let hH := hA.isHermitian.sub hB.isHermitian
  obtain ⟨hp,hn⟩ := positive_negative_counts_pos hH htr hne
  obtain ⟨hp',hn'⟩ := inertia_le_ranks_of_sub hA hB
  have hr := rank_eq_positiveCount_add_negativeCount hH
  change positiveCount hH ≤ A.rank at hp'
  change negativeCount hH ≤ B.rank at hn'
  refine ⟨hH, htr, ?_⟩
  change (A - B).rank = 2
  omega

end PauliTomography

#print axioms PauliTomography.rank_two_of_orthogonal_blocks
