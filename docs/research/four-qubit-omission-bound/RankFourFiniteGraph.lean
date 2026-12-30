import CompatibleFibreCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.StdBasis

open Finset

namespace PauliTomography

abbrev ActiveFour := Fin 4 → ZMod 2
abbrev CentralTwo := Fin 2 → ZMod 2
abbrev FibreLabel := ActiveFour × CentralTwo

/-- Coordinate helpers for the rank-four symplectic normal form. -/
def activePairing (x y : ActiveFour) : ZMod 2 :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

def activeUnit (i : Fin 4) : ActiveFour := Pi.single i 1

noncomputable def activeLineBasis : Module.Basis (Fin 4) (ZMod 2) ActiveFour := Pi.basisFun (ZMod 2) _

@[simp] theorem activeLineBasis_apply (i : Fin 4) : activeLineBasis i = activeUnit i := by
  simp [activeLineBasis, activeUnit]

/-- Three disjoint anticommuting pairs in a fibre model. -/
def ThreeFibrePairs (T : Set FibreLabel) : Prop :=
  ∃ e : Fin 3 × Bool ↪ FibreLabel, (∀ u, e u ∈ T) ∧
    ∀ i, activePairing (e (i, false)).1 (e (i, true)).1 ≠ 0

/-- The labels allowed in the fibre at a fixed active projection. -/
noncomputable def fibre (T : Set FibreLabel) (x : ActiveFour) : Finset CentralTwo := by
  classical
  exact univ.filter fun c => (x, c) ∈ T

@[simp] theorem mem_fibre {T : Set FibreLabel} {x : ActiveFour} {c : CentralTwo} :
    c ∈ fibre T x ↔ (x,c) ∈ T := by
  classical
  simp [fibre]

/-- In the fixed normal form, a complete first direction has a label at every
central frequency. -/
theorem complete_first_labels {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (c : CentralTwo) :
    (activeUnit 0, c) ∈ T := mem_fibre.mp (hC ▸ mem_univ c)

private theorem activePairing_first (x : ActiveFour) :
    activePairing (activeUnit 0) x = x 1 := by
  simp [activePairing, activeUnit]

private theorem activePairing_first_symm (x : ActiveFour) :
    activePairing x (activeUnit 0) = x 1 := by
  simp [activePairing, activeUnit]

private def centralEmbedding : Fin 3 ↪ CentralTwo :=
  ⟨fun i => fun j => if j = 0 then ((i.val / 2 : ℕ) : ZMod 2)
    else ((i.val % 2 : ℕ) : ZMod 2), by decide⟩

/-- If the unit direction has a complete fibre, three distinct omitted
labels pairing with it already furnish three disjoint pairs. -/
theorem no_three_neighbour_labels {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T) :
    ¬ ∃ e : Fin 3 ↪ FibreLabel, (∀ i, e i ∈ T) ∧
      ∀ i, (e i).1 1 ≠ 0 := by
  rintro ⟨e, he, hne⟩
  apply hNo
  let f (z : Fin 3 × Bool) : FibreLabel :=
    if z.2 then e z.1 else (activeUnit 0, centralEmbedding z.1)
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hij
    cases b <;> cases c
    · have hc : centralEmbedding i = centralEmbedding j := congrArg Prod.snd hij
      rw [centralEmbedding.injective hc]
    · have hc := congrArg (fun y : FibreLabel => y.1 1) hij
      exact (hne j (by simpa [f, activeUnit, Pi.single_apply] using hc.symm)).elim
    · have hc := congrArg (fun y : FibreLabel => y.1 1) hij
      exact (hne i (by simpa [f, activeUnit, Pi.single_apply] using hc)).elim
    · have hc : e i = e j := hij
      rw [e.injective hc]
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · rintro ⟨i,b⟩
    cases b
    · exact complete_first_labels hC _
    · exact he i
  · intro i
    change activePairing (activeUnit 0) (e i).1 ≠ 0
    rw [activePairing_first]
    exact hne i

end PauliTomography

#print axioms PauliTomography.no_three_neighbour_labels
