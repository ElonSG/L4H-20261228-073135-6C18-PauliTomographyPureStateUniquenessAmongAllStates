import FrozenFibrePairing
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Matrix Finset

namespace PauliTomography

/-- The binary linear span of the original omitted frozen labels. -/
noncomputable def omittedBinarySpan {n : ℕ} (S : Set (PauliLabel n)) :
    Submodule (ZMod 2) (BinaryPauli n) :=
  Submodule.span (ZMod 2) (Set.range (fun p : omittedLabels S => frozenBinaryEquiv n p.val))

def binaryEvaluation {n : ℕ} {ι : Type*} (f : ι → BinaryPauli n) :
    BinaryPauli n →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x i := frozenBinaryPairing (f i) x
  map_add' x y := funext fun i => frozenBinaryPairing_add_right (f i) x y
  map_smul' s x := funext fun i => frozenBinaryPairing_smul_right s (f i) x

/-- The label Gram matrix and the evaluation map on the span have the
same rank. -/
theorem omitted_rank_eq_evaluation_rank {n : ℕ} (S : Set (PauliLabel n)) :
    (omittedCommutationMatrix S).rank =
      Module.finrank (ZMod 2) (LinearMap.range
        ((binaryEvaluation (fun p : omittedLabels S => frozenBinaryEquiv n p.val)).comp
          (omittedBinarySpan S).subtype)) := by
  let v (p : omittedLabels S) := frozenBinaryEquiv n p.val
  let W := omittedBinarySpan S
  let E := binaryEvaluation v
  let L := E.comp W.subtype
  let M := omittedCommutationMatrix S
  have hcol (p : omittedLabels S) : M.col p = E (v p) := by
    funext q
    exact commutationPairing_eq_binary _ _
  have hspan : Submodule.span (ZMod 2) (Set.range M.col) = W.map E := by
    unfold W omittedBinarySpan
    rw [Submodule.map_span]
    congr 1
    rw [← Set.range_comp, show M.col = E ∘ v from funext hcol]
  have hL : LinearMap.range L = W.map E := by
    unfold L
    rw [LinearMap.range_comp, Submodule.range_subtype]
  change M.rank = Module.finrank (ZMod 2) (LinearMap.range L)
  rw [Matrix.rank_eq_finrank_span_cols, hspan, hL]

/-- A rank bound and sufficiently large omitted span give two independent
radical directions, as binary vectors centralized by all omissions. -/
theorem exists_radical_pair_of_rank_gap {n : ℕ} (S : Set (PauliLabel n))
    (hgap : (omittedCommutationMatrix S).rank + 2 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)) :
    ∃ a b : BinaryPauli n, a ∈ omittedBinarySpan S ∧ b ∈ omittedBinarySpan S ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      frozenBinaryPairing a b = 0 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv n q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv n q) b = 0 := by
  classical
  let v (p : omittedLabels S) := frozenBinaryEquiv n p.val
  let W := omittedBinarySpan S
  let E := binaryEvaluation v
  let L := E.comp W.subtype
  have hRank : (omittedCommutationMatrix S).rank = Module.finrank (ZMod 2) (LinearMap.range L) :=
    omitted_rank_eq_evaluation_rank S
  have hd : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have hdim := L.finrank_range_add_finrank_ker
    change (omittedCommutationMatrix S).rank + 2 ≤ Module.finrank (ZMod 2) W at hgap
    omega
  let K := LinearMap.ker L
  have hdim : 2 ≤ Module.finrank (ZMod 2) K := hd
  let : Module.Free (ZMod 2) ↥K := Module.Free.of_divisionRing (ZMod 2) ↥K
  let B := Module.finBasis (ZMod 2) ↥K
  let a₀ : Fin (Module.finrank (ZMod 2) K) := ⟨0, by omega⟩
  let b₀ : Fin (Module.finrank (ZMod 2) K) := ⟨1, by omega⟩
  have hne : a₀ ≠ b₀ := by intro h; have he := congrArg Fin.val h; simp [a₀,b₀] at he
  let a : BinaryPauli n := (B a₀ : W).val
  let b : BinaryPauli n := (B b₀ : W).val
  have hza : a ≠ 0 := by
    intro h
    apply B.ne_zero a₀
    exact Subtype.ext (Subtype.ext h)
  have hzb : b ≠ 0 := by
    intro h
    apply B.ne_zero b₀
    exact Subtype.ext (Subtype.ext h)
  have hab : a ≠ b := by
    intro h
    exact hne (B.injective (Subtype.ext (Subtype.ext h)))
  have heval (p : omittedLabels S) : frozenBinaryPairing (v p) a = 0 ∧ frozenBinaryPairing (v p) b = 0 := by
    have hA : L (B a₀ : W) = 0 := (B a₀).property
    have hB : L (B b₀ : W) = 0 := (B b₀).property
    exact ⟨congrFun hA p,congrFun hB p⟩
  have hcomm : frozenBinaryPairing a b = 0 := by
    have hle : W ≤ LinearMap.ker (binaryPairingLinear a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change frozenBinaryPairing a (v p) = 0
      rw [frozenBinaryPairing_symm]
      exact (heval p).1
    exact hle (B b₀ : W).property
  exact ⟨a,b,(B a₀ : W).property,(B b₀ : W).property,hza,hzb,hab,hcomm,
    fun q hq => heval ⟨q,mem_omittedLabels.mpr hq⟩⟩

theorem exists_central_pair_of_rank_gap {n : ℕ} (S : Set (PauliLabel n))
    (hgap : (omittedCommutationMatrix S).rank + 2 ≤ Module.finrank (ZMod 2) (omittedBinarySpan S)) :
    ∃ a b : BinaryPauli n, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      frozenBinaryPairing a b = 0 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv n q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv n q) b = 0 := by
  obtain ⟨a,b,_,_,ha,hb,hab,hp,hc⟩ := exists_radical_pair_of_rank_gap S hgap
  exact ⟨a,b,ha,hb,hab,hp,hc⟩

end PauliTomography

#print axioms PauliTomography.exists_central_pair_of_rank_gap
