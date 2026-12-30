import FrozenSymplecticLabels

open Matrix Unitary

namespace PauliTomography

/-- Composition of physical transvection label permutations. -/
def frozenTransvectionChain {n : ℕ} : List (PauliLabel n) → (PauliLabel n ≃ PauliLabel n)
  | [] => Equiv.refl _
  | d :: t => (frozenTransvectionEquiv d).trans (frozenTransvectionChain t)

/-- The product of the same Pauli quarter-turns, in conjugation order. -/
noncomputable def pauliQuarterTurnChain {n : ℕ} : List (PauliLabel n) → unitary (RegisterMatrix n)
  | [] => 1
  | d :: t => pauliQuarterTurnChain t * pauliQuarterTurn d

/-- A chain of binary transvections acts on every frozen measurement by
the verified unitary product and a nonzero scalar. -/
theorem frozenTransvectionChain_realized {n : ℕ} (t : List (PauliLabel n)) :
    ∃ s : PauliLabel n → ℂ, (∀ q, s q ≠ 0) ∧
      ∀ q, conjStarAlgAut ℂ (RegisterMatrix n) (pauliQuarterTurnChain t) (pauliObservable q) =
        s q • pauliObservable (frozenTransvectionChain t q) := by
  induction t with
  | nil =>
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun q => ?_⟩
    simp [pauliQuarterTurnChain, frozenTransvectionChain]
  | cons d t ih =>
    obtain ⟨s,hs,he⟩ := frozenTransvection_realized d
    obtain ⟨v,hv,hact⟩ := ih
    refine ⟨fun q => s q * v (frozenTransvectionEquiv d q), fun q => mul_ne_zero (hs q) (hv _), ?_⟩
    intro q
    simp only [pauliQuarterTurnChain, frozenTransvectionChain, Equiv.trans_apply,
      conjStarAlgAut_mul_apply, he, map_smul, hact, smul_smul]

/-- The binary coordinate image of a physical quarter-turn chain, stated
in terms of its action on every label. -/
theorem frozenTransvectionEquiv_binary {n : ℕ} (d q : PauliLabel n) :
    frozenBinaryEquiv n (frozenTransvectionEquiv d q) =
      binaryTransvection (frozenBinaryEquiv n d) (frozenBinaryEquiv n q) := by
  unfold frozenTransvectionEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end PauliTomography

#print axioms PauliTomography.frozenTransvectionChain_realized
