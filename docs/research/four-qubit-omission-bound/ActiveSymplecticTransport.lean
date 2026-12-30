import RankFourOneNeighbour

open Finset

namespace PauliTomography

theorem activePairing_add_left (x y z : ActiveFour) :
    activePairing (x + y) z = activePairing x z + activePairing y z := by
  unfold activePairing
  simp only [Pi.add_apply]
  ring

theorem activePairing_add_right (x y z : ActiveFour) :
    activePairing x (y + z) = activePairing x y + activePairing x z := by
  unfold activePairing
  simp only [Pi.add_apply]
  ring

theorem activePairing_smul_left (a : ZMod 2) (x y : ActiveFour) :
    activePairing (a • x) y = a * activePairing x y := by
  unfold activePairing
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem activePairing_smul_right (a : ZMod 2) (x y : ActiveFour) :
    activePairing x (a • y) = a * activePairing x y := by
  unfold activePairing
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem activePairing_symmetric (x y : ActiveFour) :
    activePairing x y = activePairing y x := by
  unfold activePairing
  ring

theorem activePairing_alternating (x : ActiveFour) : activePairing x x = 0 := by
  have h : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
  unfold activePairing
  rw [h, zero_add, h]

private theorem two_cancel : ∀ a : ZMod 2, a + a = 0 := by decide

private theorem add_self_active (x : ActiveFour) : x + x = 0 := by
  funext i
  exact two_cancel (x i)

private def activeTransvection (d : ActiveFour) : ActiveFour →ₗ[ZMod 2] ActiveFour where
  toFun x := x + activePairing x d • d
  map_add' x y := by
    simp only [activePairing_add_left, add_smul]
    abel
  map_smul' a x := by
    simp only [activePairing_smul_left, smul_add, RingHom.id_apply, smul_smul]

private theorem transvection_apply (d x : ActiveFour) :
    activeTransvection d x = x + activePairing x d • d := rfl

private theorem transvection_involutive (d : ActiveFour) :
    Function.Involutive (activeTransvection d) := by
  intro x
  simp only [transvection_apply, activePairing_add_left, activePairing_smul_left,
    activePairing_alternating, mul_zero, add_zero, add_assoc, ← add_smul, two_cancel,
    zero_smul]

private theorem transvection_preserves_pairing (d x y : ActiveFour) :
    activePairing (activeTransvection d x) (activeTransvection d y) = activePairing x y := by
  simp only [transvection_apply, activePairing_add_left, activePairing_add_right,
    activePairing_smul_left, activePairing_smul_right, activePairing_alternating,
    mul_zero, add_zero]
  rw [activePairing_symmetric d y, mul_comm (activePairing y d), add_assoc, two_cancel, add_zero]

private def activeTransvectionEquiv (d : ActiveFour) : ActiveFour ≃ₗ[ZMod 2] ActiveFour where
  toLinearMap := activeTransvection d
  invFun := activeTransvection d
  left_inv := transvection_involutive d
  right_inv := transvection_involutive d

private theorem transvection_equiv_apply (d x : ActiveFour) :
    activeTransvectionEquiv d x = x + activePairing x d • d := rfl

private theorem transvection_maps (x y : ActiveFour) (h : activePairing x y = 1) :
    activeTransvectionEquiv (x + y) x = y := by
  rw [transvection_equiv_apply, activePairing_add_right, activePairing_alternating,
    zero_add, h, one_smul, ← add_assoc, add_self_active, zero_add]

private theorem supports_common_partner :
    ∀ x : ActiveFour, x ≠ 0 → x ≠ activeUnit 0 →
      ∃ y : ActiveFour, activePairing x y = 1 ∧ activePairing y (activeUnit 0) = 1 := by decide

/-- A symplectic relabelling sends any nonzero active label to the first
direction. The Fourier calculation can retain its original physical basis. -/
theorem exists_active_transport (α : ActiveFour) (hα : α ≠ 0) :
    ∃ e : ActiveFour ≃ₗ[ZMod 2] ActiveFour, e α = activeUnit 0 ∧
      ∀ x y, activePairing (e x) (e y) = activePairing x y := by
  by_cases h : α = activeUnit 0
  · exact ⟨LinearEquiv.refl _ _, h, fun _ _ => rfl⟩
  obtain ⟨y,h1,h2⟩ := supports_common_partner α hα h
  let e1 := activeTransvectionEquiv (α + y)
  let e2 := activeTransvectionEquiv (y + activeUnit 0)
  refine ⟨e1.trans e2, ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, show e1 α = y from transvection_maps α y h1]
    exact transvection_maps y (activeUnit 0) h2
  · intro x z
    change activePairing (activeTransvection _ (activeTransvection _ x))
      (activeTransvection _ (activeTransvection _ z)) = _
    rw [transvection_preserves_pairing, transvection_preserves_pairing]

/-- The compatible choice theorem is independent of which complete
nonzero direction is named first. -/
theorem compatible_fibre_of_any_complete_direction {T : Set FibreLabel}
    (α : ActiveFour) (hα : α ≠ 0)
    (hC : fibre T α = univ) (hNo : ¬ThreeFibrePairs T)
    (hspan : Submodule.span (ZMod 2) (activeProjections T) = ⊤) :
    ∃ z : ActiveFour →ₗ[ZMod 2] CentralTwo, CompatibleFibreSelection (fibre T) z := by
  classical
  obtain ⟨e,he,hform⟩ := exists_active_transport α hα
  let T' : Set FibreLabel := {p | (e.symm p.1, p.2) ∈ T}
  have hf (x : ActiveFour) : fibre T' (e x) = fibre T x := by
    ext c
    simp only [mem_fibre, T', Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply]
  have hC' : fibre T' (activeUnit 0) = univ := he ▸ (hf α).trans hC
  have hNo' : ¬ThreeFibrePairs T' := by
    rintro ⟨f,hf',hp⟩
    let g : FibreLabel ↪ FibreLabel :=
      ⟨fun x => (e.symm x.1,x.2), by
        intro a b h
        have hfst : e.symm a.1 = e.symm b.1 := congrArg Prod.fst h
        have hsnd := congrArg Prod.snd h
        exact Prod.ext (e.symm.injective hfst) hsnd⟩
    apply hNo
    refine ⟨f.trans g, fun i => hf' i, ?_⟩
    intro i
    change activePairing (e.symm (f (i,false)).1) (e.symm (f (i,true)).1) ≠ 0
    rw [← hform, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hp i
  have hproj : e '' activeProjections T = activeProjections T' := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨y,c⟩,hy,rfl⟩, rfl⟩
      exact ⟨(e y,c), by simpa [T'] using hy, rfl⟩
    · rintro ⟨⟨y,c⟩,hy,rfl⟩
      exact ⟨e.symm y, ⟨(e.symm y,c),hy,rfl⟩,e.apply_symm_apply y⟩
  have ht : Submodule.span (ZMod 2) (activeProjections T') = ⊤ := by
    rw [← hproj]
    change Submodule.span (ZMod 2) (e.toLinearMap '' activeProjections T) = ⊤
    rw [← Submodule.map_span, hspan]
    apply top_unique
    intro x _
    exact Submodule.mem_map.mpr ⟨e.symm x, Submodule.mem_top, e.apply_symm_apply x⟩
  obtain ⟨z,hz⟩ := compatible_fibre_of_rank_four_support hC' hNo' ht
  refine ⟨z.comp e.toLinearMap, fun x hx => ?_⟩
  have hx' : e x ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
  have hz' := hz (e x) hx'
  rw [hf x] at hz'
  exact hz'

end PauliTomography

#print axioms PauliTomography.exists_active_transport
#print axioms PauliTomography.compatible_fibre_of_any_complete_direction
