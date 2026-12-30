import RankEightPauliEntries

open Finset

namespace PauliTomography
namespace BasisCube

def dualCharacter (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (w : CubeVertex) : CubeVertex :=
  fun i => cubeDot w (F (cubeUnit i))

theorem cubeDot_unit (w : CubeVertex) (i : Fin 4) : cubeDot w (cubeUnit i) = w i := by
  unfold cubeDot
  rw [Finset.sum_eq_single i]
  · simp [cubeUnit]
  · intro j _ hj
    simp [cubeUnit, Pi.single_eq_of_ne hj]
  · simp

theorem dualCharacter_dot (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (w x : CubeVertex) :
    cubeDot (dualCharacter F w) x = cubeDot w (F x) := by
  have hx : ∑ i, x i • cubeUnit i = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [cubeUnit]
    · intro i _ hi
      simp [cubeUnit, Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  let ℓ : CubeVertex →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun y => cubeDot w y
    map_add' := fun u v => by simp [cubeDot, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      simp only [cubeDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring) }
  have he := congrArg (fun y => ℓ (F y)) hx
  rw [map_sum, map_sum] at he
  simp_rw [map_smul, smul_eq_mul, mul_comm (x _)] at he
  exact he

theorem dualCharacter_injective (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) :
    Function.Injective (dualCharacter F) := by
  intro w v h
  funext i
  have he := (dualCharacter_dot F w (F.symm (cubeUnit i))).symm.trans
    ((congrArg (fun z => cubeDot z (F.symm (cubeUnit i))) h).trans
      (dualCharacter_dot F v (F.symm (cubeUnit i))))
  simpa only [F.apply_symm_apply, cubeDot_unit] using he

noncomputable def dualCharacterEquiv (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) :
    CubeVertex ≃ CubeVertex :=
  Equiv.ofBijective (dualCharacter F) ⟨dualCharacter_injective F,
    Finite.surjective_of_injective (dualCharacter_injective F)⟩

def flipPhaseEquiv : PauliLabel 4 ≃ CubeVertex × CubeVertex where
  toFun p := (pauliFlip p, pauliPhase p)
  invFun t i := letterBinary.symm (t.1 i, t.2 i)
  left_inv p := by
    funext i
    change letterBinary.symm ((letterBinary (p i)).1, (letterBinary (p i)).2) = p i
    exact letterBinary.symm_apply_apply _
  right_inv t := by
    apply Prod.ext
    · funext i
      change (letterBinary (letterBinary.symm (t.1 i, t.2 i))).1 = _
      rw [Equiv.apply_symm_apply]
    · funext i
      change (letterBinary (letterBinary.symm (t.1 i, t.2 i))).2 = _
      rw [Equiv.apply_symm_apply]

/-- Carry the computational coordinate system from `F` to the standard
basis. The flip uses the inverse map, and the character uses the dual map. -/
noncomputable def basisPauli (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) :
    PauliLabel 4 ≃ PauliLabel 4 :=
  flipPhaseEquiv.trans ((F.symm.toEquiv.prodCongr (dualCharacterEquiv F)).trans flipPhaseEquiv.symm)

theorem basisPauli_flip (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (p : PauliLabel 4) :
    pauliFlip (basisPauli F p) = F.symm (pauliFlip p) := by
  exact congrArg Prod.fst (flipPhaseEquiv.apply_symm_apply
    (F.symm (pauliFlip p), dualCharacter F (pauliPhase p)))

theorem basisPauli_phase (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (p : PauliLabel 4) :
    pauliPhase (basisPauli F p) = dualCharacter F (pauliPhase p) := by
  exact congrArg Prod.snd (flipPhaseEquiv.apply_symm_apply
    (F.symm (pauliFlip p), dualCharacter F (pauliPhase p)))

def basisRegisterIndex (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) : QubitIndex 4 ≃ QubitIndex 4 :=
  (binaryRegisterEquiv 4).trans (F.symm.toEquiv.trans (binaryRegisterEquiv 4).symm)

theorem basisRegisterIndex_inv_bits (F : CubeVertex ≃ₗ[ZMod 2] CubeVertex) (i : QubitIndex 4) :
    binaryRegisterEquiv 4 ((basisRegisterIndex F).symm i) = F (binaryRegisterEquiv 4 i) :=
  (binaryRegisterEquiv 4).apply_symm_apply _

end BasisCube
end PauliTomography

#print axioms PauliTomography.BasisCube.dualCharacter_dot
