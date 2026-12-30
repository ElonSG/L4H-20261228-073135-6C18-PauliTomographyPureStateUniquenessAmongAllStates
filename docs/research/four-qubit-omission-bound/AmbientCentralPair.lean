import OmittedRadical
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

open Matrix Finset

namespace PauliTomography

def pauliBilinForm (n : ℕ) : LinearMap.BilinForm (ZMod 2) (BinaryPauli n) where
  toFun := binaryPairingLinear
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact frozenBinaryPairing_add_left a b x
  map_smul' s a := by
    apply LinearMap.ext
    intro x
    exact frozenBinaryPairing_smul_left s a x

theorem pauliBilinForm_apply {n : ℕ} (a b : BinaryPauli n) :
    pauliBilinForm n a b = frozenBinaryPairing a b := rfl

theorem pauliBilinForm_nondegenerate (n : ℕ) :
    (pauliBilinForm n).Nondegenerate := by
  constructor
  · intro a ha
    by_contra hne
    obtain ⟨b,hb⟩ := frozenBinaryPairing_nondegenerate a hne
    have hz := ha b
    rw [pauliBilinForm_apply, hb] at hz
    exact one_ne_zero hz
  · intro b hb
    by_contra hne
    obtain ⟨a,ha⟩ := frozenBinaryPairing_nondegenerate b hne
    have hz := hb a
    rw [pauliBilinForm_apply, frozenBinaryPairing_symm, ha] at hz
    exact one_ne_zero hz

theorem binary_finrank (n : ℕ) : Module.finrank (ZMod 2) (BinaryPauli n) = 2 * n := by
  unfold BinaryPauli
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, Nat.mul_comm]

theorem central_pair_in_dimension_three {n : ℕ}
    (V : Submodule (ZMod 2) (BinaryPauli n)) (hV : 3 ≤ Module.finrank (ZMod 2) V) :
    ∃ a ∈ V, ∃ b ∈ V, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ frozenBinaryPairing a b = 0 := by
  classical
  let BV := Module.finBasis (ZMod 2) ↥V
  let i : Fin (Module.finrank (ZMod 2) V) := ⟨0,by omega⟩
  let a : BinaryPauli n := (BV i).val
  have ha : a ≠ 0 := fun h => BV.ne_zero i (Subtype.ext h)
  let E := (binaryPairingLinear a).comp V.subtype
  have hrange : Module.finrank (ZMod 2) (LinearMap.range E) ≤ 1 := by
    have hf := (LinearMap.range E).finrank_le
    simpa only [Module.finrank_self] using hf
  let W := LinearMap.ker E
  have hW : 2 ≤ Module.finrank (ZMod 2) W := by
    have hdim := E.finrank_range_add_finrank_ker
    change 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker E)
    omega
  let : Module.Free (ZMod 2) ↥W := Module.Free.of_divisionRing (ZMod 2) ↥W
  let BW := Module.finBasis (ZMod 2) ↥W
  let j : Fin (Module.finrank (ZMod 2) W) := ⟨0,by omega⟩
  let k : Fin (Module.finrank (ZMod 2) W) := ⟨1,by omega⟩
  have hjk : j ≠ k := by
    intro h
    have he := congrArg Fin.val h
    simp [j,k] at he
  let b₀ : BinaryPauli n := ((BW j).val : V).val
  let b₁ : BinaryPauli n := ((BW k).val : V).val
  have hb₀ : b₀ ≠ 0 := fun h => BW.ne_zero j (Subtype.ext (Subtype.ext h))
  have hb₁ : b₁ ≠ 0 := fun h => BW.ne_zero k (Subtype.ext (Subtype.ext h))
  have hb : b₀ ≠ b₁ := fun h => hjk (BW.injective (Subtype.ext (Subtype.ext h)))
  by_cases hz : a = b₀
  · exact ⟨a,(BV i).property,b₁,(BW k).val.property,ha,hb₁,hz ▸ hb,(BW k).property⟩
  · exact ⟨a,(BV i).property,b₀,(BW j).val.property,ha,hb₀,hz,(BW j).property⟩

/-- If the omitted span has dimension at most five, its ambient orthogonal
space contains two independent commuting vectors. -/
theorem exists_central_pair_of_small_span (S : Set (PauliLabel 4))
    (hspan : Module.finrank (ZMod 2) (omittedBinarySpan S) ≤ 5) :
    ∃ a b : BinaryPauli 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      frozenBinaryPairing a b = 0 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0 := by
  classical
  let W := omittedBinarySpan S
  let V := (pauliBilinForm 4).orthogonal W
  have hd : 3 ≤ Module.finrank (ZMod 2) V := by
    unfold V
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4), binary_finrank]
    change Module.finrank (ZMod 2) W ≤ 5 at hspan
    omega
  obtain ⟨a,ha,b,hb,ha0,hb0,hab,hpair⟩ := central_pair_in_dimension_three V hd
  refine ⟨a,b,ha0,hb0,hab,hpair,?_⟩
  intro q hq
  have hqW : frozenBinaryEquiv 4 q ∈ W :=
    Submodule.subset_span ⟨⟨q,mem_omittedLabels.mpr hq⟩,rfl⟩
  exact ⟨ha _ hqW,hb _ hqW⟩

end PauliTomography

#print axioms PauliTomography.exists_central_pair_of_small_span
