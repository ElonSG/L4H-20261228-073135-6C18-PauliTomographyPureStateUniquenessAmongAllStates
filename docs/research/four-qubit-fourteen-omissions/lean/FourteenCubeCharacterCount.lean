import RankEightCube
import Mathlib.Data.Finset.Powerset

open Finset

namespace PauliTomography

private def oddCharacters (i : Fin 4) : Finset CubeVertex :=
  univ.filter fun w => w i = 1

private theorem oddCharacters_card (i : Fin 4) : (oddCharacters i).card = 8 :=
  (show ∀ i : Fin 4, (oddCharacters i).card = 8 by decide +kernel) i

private theorem oddCharacters_inter_card (i j : Fin 4) (h : i ≠ j) :
    (oddCharacters i ∩ oddCharacters j).card = 4 :=
  (show ∀ i j : Fin 4, i ≠ j → (oddCharacters i ∩ oddCharacters j).card = 4 by
    decide +kernel) i j h

private def survivingCharacterSets : Finset (Finset CubeVertex) :=
  (univ : Finset (Fin 4)).biUnion fun i => (oddCharacters i).powersetCard 5

private theorem survivingCharacterSets_card : survivingCharacterSets.card = 224 := by
  classical
  have hDis : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun i => (oddCharacters i).powersetCard 5) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro W hi hj
    obtain ⟨hi, hc⟩ := Finset.mem_powersetCard.mp hi
    have hj := (Finset.mem_powersetCard.mp hj).1
    have hsub : W ⊆ oddCharacters i ∩ oddCharacters j :=
      fun _ hw => Finset.mem_inter.mpr ⟨hi hw, hj hw⟩
    have hcard := Finset.card_le_card hsub
    rw [hc, oddCharacters_inter_card i j hij] at hcard
    omega
  rw [survivingCharacterSets, Finset.card_biUnion hDis]
  simp [Finset.card_powersetCard, oddCharacters_card]
  decide

/-- In coordinates where the independent shifts are the four coordinate
directions, 2,779 of the 3,003 five-character measured sets contain
an even character for every shift. -/
theorem fourteen_cube_excluded_character_sets_count :
    (((univ.erase (0 : CubeVertex)).powersetCard 5).filter
      fun W => ∀ i : Fin 4, ∃ w ∈ W, w i = 0).card = 2779 := by
  classical
  let allSets := (univ.erase (0 : CubeVertex)).powersetCard 5
  have hsub : survivingCharacterSets ⊆ allSets := by
    intro W hw
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hWi, hcard⟩ := Finset.mem_powersetCard.mp hi
    refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
    intro w hW
    have hod := (Finset.mem_filter.mp (hWi hW)).2
    refine Finset.mem_erase.mpr ⟨?_, mem_univ _⟩
    intro hz
    rw [hz, Pi.zero_apply] at hod
    exact zero_ne_one hod
  have hEq : allSets.filter (fun W => ∀ i : Fin 4, ∃ w ∈ W, w i = 0) =
      allSets \ survivingCharacterSets := by
    ext W
    rw [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hw, hEven⟩
      refine ⟨hw, fun hs => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨w, hW, h0⟩ := hEven i
      have h1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hi).1 hW)).2
      exact zero_ne_one (h0.symm.trans h1)
    · rintro ⟨hw, hn⟩
      refine ⟨hw, fun i => ?_⟩
      by_contra! h
      apply hn
      refine Finset.mem_biUnion.mpr ⟨i, mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro w hW
        exact Finset.mem_filter.mpr ⟨mem_univ _,
          (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (h w hW)⟩
      · exact (Finset.mem_powersetCard.mp hw).2
  change (allSets.filter _).card = _
  rw [hEq, Finset.card_sdiff_of_subset hsub, survivingCharacterSets_card]
  have hcard : (univ.erase (0 : CubeVertex)).card = 15 := by decide +kernel
  simp [allSets, Finset.card_powersetCard, hcard]
  decide

end PauliTomography

#print axioms PauliTomography.fourteen_cube_excluded_character_sets_count
