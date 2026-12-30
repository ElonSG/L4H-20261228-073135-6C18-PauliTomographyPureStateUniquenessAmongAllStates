import RankSixCensusSearch

open Finset

namespace PauliTomography

def rankSixCentreFibre (T : Finset SixFibreLabel) (x : SixVector) : Finset (ZMod 2) :=
  Finset.univ.filter fun z => (x,z) ∈ T

private theorem centreFibre_mem (T : Finset SixFibreLabel) (x : SixVector) (z : ZMod 2) :
    z ∈ rankSixCentreFibre T x ↔ (x,z) ∈ T := by
  simp [rankSixCentreFibre]

private theorem centreSwap_twice (a b : ZMod 2) : (a + b) + b = a :=
  (show ∀ a b : ZMod 2, (a + b) + b = a by decide) a b

private def fibreSwap (offset : SixVector → ZMod 2) : SixFibreLabel ≃ SixFibreLabel where
  toFun p := (p.1, p.2 + offset p.1)
  invFun p := (p.1, p.2 + offset p.1)
  left_inv p := Prod.ext rfl (centreSwap_twice p.2 (offset p.1))
  right_inv p := Prod.ext rfl (centreSwap_twice p.2 (offset p.1))

private theorem rankSixHasFivePairs_map_fibreSwap
    (pair : SixVector → SixVector → ZMod 2) (offset : SixVector → ZMod 2)
    (T : Finset SixFibreLabel) (h : RankSixHasFivePairs pair T) :
    RankSixHasFivePairs pair (T.map (fibreSwap offset).toEmbedding) := by
  obtain ⟨f, hf, hp⟩ := h
  exact ⟨f.trans (fibreSwap offset).toEmbedding,
    fun j => mem_map.mpr ⟨f j, hf j, rfl⟩, hp⟩

/-- The zero and one labels in a fixed direction have identical pairing
relations. A five-pair witness therefore transfers between any two
supports with the same fibre multiplicities. -/
theorem rankSixHasFivePairs_of_fibreMultiplicity
    (pair : SixVector → SixVector → ZMod 2) {T U : Finset SixFibreLabel}
    (hcard : ∀ x, (rankSixCentreFibre T x).card = (rankSixCentreFibre U x).card)
    (h : RankSixHasFivePairs pair T) :
    RankSixHasFivePairs pair U := by
  classical
  have hfibre : ∀ A B : Finset (ZMod 2), A.card = B.card →
      ∃ b : ZMod 2, ∀ z : ZMod 2, z ∈ B ↔ z+b ∈ A := by decide
  choose offset hoffset using fun x =>
    hfibre (rankSixCentreFibre T x) (rankSixCentreFibre U x) (hcard x)
  have hmap : U = T.map (fibreSwap offset).toEmbedding := by
    ext q
    obtain ⟨x,z⟩ := q
    rw [← centreFibre_mem, hoffset, centreFibre_mem, mem_map]
    constructor
    · intro hT
      exact ⟨(x,z + offset x), hT, Prod.ext rfl (centreSwap_twice _ _)⟩
    · rintro ⟨⟨y,w⟩, hp, he⟩
      change (y, w + offset y) = (x,z) at he
      have hy := congrArg Prod.fst he
      dsimp at hy
      subst y
      have hz := congrArg Prod.snd he
      dsimp at hz
      rw [← hz, centreSwap_twice]
      exact hp
  exact hmap.symm ▸ rankSixHasFivePairs_map_fibreSwap pair offset T h

end PauliTomography

#print axioms PauliTomography.rankSixHasFivePairs_of_fibreMultiplicity
