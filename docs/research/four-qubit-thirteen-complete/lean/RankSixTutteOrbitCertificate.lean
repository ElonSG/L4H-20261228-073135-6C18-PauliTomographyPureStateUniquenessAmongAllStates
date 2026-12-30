import RankSixTutteOrbitData
import RankSixTuttePackedShapes

open Finset Matrix

namespace PauliTomography

private def permDigit (p : Nat) (i : Fin 6) : Nat := (p >>> (3*i.val)) % 8

private def permAt (p : Nat) (i : Fin 6) : Fin 6 :=
  ⟨permDigit p i % 6,Nat.mod_lt _ (by decide)⟩

private def checkOrbitPerm (code p : Nat) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      (i == j || permAt p i != permAt p j) &&
      decide (rankSixCensusMatrix code i j =
        rankSixCensusMatrix code (permAt p i) (permAt p j))

private theorem orbitPerm_injective (code p : Nat) (h : checkOrbitPerm code p = true) :
    Function.Injective (permAt p) := by
  intro i j he
  have hi := List.all_eq_true.mp h i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  have hb := (Bool.and_eq_true_iff.mp hj).1
  simpa [he] using hb

private theorem orbitPerm_edges (code p : Nat) (h : checkOrbitPerm code p = true) (i j : Fin 6) :
    rankSixCensusMatrix code i j = rankSixCensusMatrix code (permAt p i) (permAt p j) := by
  have hi := List.all_eq_true.mp h i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2

/-- Coordinate permutation for a compact supplied witness. -/
def orbitPermApply (p : Nat) (x : Fin 64) : Fin 64 :=
  let bits := List.ofFn fun i : Fin 6 => x.val.testBit (permAt p i).val
  let v := BitVec.ofBoolListLE bits
  ⟨v.toNat,by
    have h := v.isLt
    simpa [bits] using h⟩

theorem orbitPermApply_bit (p : Nat) (x : Fin 64) (i : Fin 6) :
    (orbitPermApply p x).val.testBit i.val = x.val.testBit (permAt p i).val := by
  let bits := List.ofFn fun j : Fin 6 => x.val.testBit (permAt p j).val
  let v := BitVec.ofBoolListLE bits
  change v.getLsbD i.val = _
  rw [show v.getLsbD i.val = bits.getD i.val false from BitVec.getLsbD_ofBoolListLE,
    ← List.getElem_eq_getD (h := by simp [bits]) false]
  simp only [bits,List.getElem_ofFn]

private def shapeKey (m n : Fin 64) : Nat := 64*m.val+n.val

private def suppliedOrbitPerm (r : Fin rankSixCensusGraphRepresentatives.size) (m n : Fin 64) :
    Option Nat :=
  (rankSixOrbitPermutationRows[r.val]?.getD #[]).findSome? fun entry =>
    if entry % 4096 == shapeKey m n then some (entry / 4096 - 1) else none

/-- A row is skipped only if a verified automorphism sends it to a
strictly smaller shape already in the admitted shape list. -/
def verifyRankSixTutteOrbitDescent (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size)
    (m n : Fin 64) : Option (Nat × Fin 64 × Fin 64) := do
  let p ← suppliedOrbitPerm r m n
  let m' := orbitPermApply p m
  let n' := orbitPermApply p n
  if checkOrbitPerm rankSixCensusGraphRepresentatives[r] p &&
    decide ((m',n') ∈ rankSixTutteShapes k) &&
    decide (shapeKey m' n' < shapeKey m n) then
    some (p,m',n')
  else none

theorem verifyRankSixTutteOrbitDescent_sound (k : Nat) (r : Fin rankSixCensusGraphRepresentatives.size)
    (m n : Fin 64) (p : Nat) (m' n' : Fin 64)
    (h : verifyRankSixTutteOrbitDescent k r m n = some (p,m',n')) :
    ∃ e : Equiv.Perm (Fin 6),
      (∀ i j, rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] i j =
        rankSixCensusMatrix rankSixCensusGraphRepresentatives[r] (e i) (e j)) ∧
      (∀ i : Fin 6, m'.val.testBit i.val = m.val.testBit (e i).val) ∧
      (∀ i : Fin 6, n'.val.testBit i.val = n.val.testBit (e i).val) ∧
      (m',n') ∈ rankSixTutteShapes k ∧
      64*m'.val + n'.val < 64*m.val + n.val := by
  unfold verifyRankSixTutteOrbitDescent at h
  cases hs : suppliedOrbitPerm r m n with
  | none => simp [hs] at h
  | some q =>
    rw [hs] at h
    change (if checkOrbitPerm rankSixCensusGraphRepresentatives[r] q &&
      decide ((orbitPermApply q m,orbitPermApply q n) ∈ rankSixTutteShapes k) &&
      decide (shapeKey (orbitPermApply q m) (orbitPermApply q n) < shapeKey m n) then
      some (q,orbitPermApply q m,orbitPermApply q n) else none) = some (p,m',n') at h
    split at h
    · next hh =>
      cases h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      let f := permAt p
      have hi := orbitPerm_injective _ _ hh.1.1
      let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
      exact ⟨e,orbitPerm_edges _ _ hh.1.1,orbitPermApply_bit p m,orbitPermApply_bit p n,hh.1.2,hh.2⟩
    · simp at h

end PauliTomography

#print axioms PauliTomography.verifyRankSixTutteOrbitDescent_sound
