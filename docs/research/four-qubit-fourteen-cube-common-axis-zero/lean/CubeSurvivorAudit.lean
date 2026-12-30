import RankEightPauliEntries
import Mathlib.Data.Finset.Powerset

open Finset

namespace PauliTomography
namespace CubeCompletion

def oddAlong (i : Fin 4) : Finset CubeVertex := univ.filter fun w => w i = 1

theorem oddAlong_card (i : Fin 4) : (oddAlong i).card = 8 :=
  (show ∀ i : Fin 4, (oddAlong i).card = 8 by decide +kernel) i

theorem unique_common_odd_axis (W : Finset CubeVertex) (hCard : W.card = 5)
    (hSurvives : ¬∀ i : Fin 4, ∃ w ∈ W, w i = 0) :
    ∃! i : Fin 4, ∀ w ∈ W, w i = 1 := by
  classical
  push Not at hSurvives
  obtain ⟨i, hi⟩ := hSurvives
  have hi' (w) (hw : w ∈ W) : w i = 1 :=
    (show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) _ (hi w hw)
  refine ⟨i, hi', fun j hj => ?_⟩
  by_contra hn
  have hsub : W ⊆ oddAlong i ∩ oddAlong j :=
    fun w hw => mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hi' w hw⟩, mem_filter.mpr ⟨mem_univ _, hj w hw⟩⟩
  have hsmall := (show ∀ i j : Fin 4, i ≠ j → (oddAlong i ∩ oddAlong j).card = 4 by
    decide +kernel) i j (Ne.symm hn)
  have hc := card_le_card hsub
  omega

def tailBits (w : CubeVertex) : CentralThree := fun j => w j.succ

theorem tail_on_paired_axis_injective :
    Set.InjOn tailBits {w : CubeVertex | w 0 = 1} := by
  intro x hx y hy h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hx.trans hy.symm
  · exact congrFun h j

theorem omitted_odd_characters_count (W : Finset CubeVertex) (hCard : W.card = 5)
    (hW : ∀ w ∈ W, w 0 = 1) : (oddAlong 0 \ W).card = 3 := by
  have hsub : W ⊆ oddAlong 0 := fun w hw => mem_filter.mpr ⟨mem_univ _, hW w hw⟩
  rw [card_sdiff_of_subset hsub, oddAlong_card, hCard]

private def freshSurvivor : Finset CubeVertex :=
  {cubeUnit 0, cubeUnit 0 + cubeUnit 1, cubeUnit 0 + cubeUnit 2,
    cubeUnit 0 + cubeUnit 1 + cubeUnit 3, cubeUnit 0 + cubeUnit 1 + cubeUnit 2 + cubeUnit 3}

theorem fresh_survivor_audit :
    freshSurvivor.card = 5 ∧ (∀ w ∈ freshSurvivor, w 0 = 1) ∧
    (oddAlong 0 \ freshSurvivor).image tailBits =
      ({Pi.single 0 1 + Pi.single 1 1, Pi.single 2 1, Pi.single 1 1 + Pi.single 2 1} :
        Finset CentralThree) := by
  decide +kernel

end CubeCompletion
end PauliTomography

#print axioms PauliTomography.CubeCompletion.unique_common_odd_axis
#print axioms PauliTomography.CubeCompletion.fresh_survivor_audit
