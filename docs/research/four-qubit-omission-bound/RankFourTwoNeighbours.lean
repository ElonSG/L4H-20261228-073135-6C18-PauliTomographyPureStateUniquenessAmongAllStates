import RankFourFiniteGraph
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

open Finset

namespace PauliTomography

private theorem activeUnit_first_second : activeUnit 0 1 = 0 := by decide

theorem nodup_six_of_pairwise {α : Type*} (a b c d e f : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    List.Nodup [a,b,c,d,e,f] := by
  simp_all

theorem three_embedding_of_distinct {α : Type*} (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

private theorem six_injective_of_pairwise {α : Type*}
    (a b c d e f : α)
    (h : List.Nodup [a,b,c,d,e,f]) :
    Function.Injective (fun z : Fin 3 × Bool =>
      if z.2 then ![b,d,f] z.1 else ![a,c,e] z.1) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at h
  rintro ⟨i,p⟩ ⟨j,q⟩ hij
  fin_cases i <;> fin_cases j <;> cases p <;> cases q <;> simp_all

theorem three_pairs_of_six_distinct {T : Set FibreLabel}
    (a b c d e f : FibreLabel)
    (h : List.Nodup [a,b,c,d,e,f])
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T) (hf : f ∈ T)
    (h₁ : activePairing a.1 b.1 ≠ 0) (h₂ : activePairing c.1 d.1 ≠ 0)
    (h₃ : activePairing e.1 f.1 ≠ 0) : ThreeFibrePairs T := by
  let g (z : Fin 3 × Bool) := if z.2 then ![b,d,f] z.1 else ![a,c,e] z.1
  refine ⟨⟨g, six_injective_of_pairwise a b c d e f h⟩, ?_, ?_⟩
  · rintro ⟨i,p⟩
    fin_cases i <;> cases p <;> simp_all [g]
  · intro i
    fin_cases i <;> simp_all [g]

/-- With exactly two distinct neighbours of a complete first fibre and
no matching of size three, the remaining labels commute pairwise. -/
theorem commute_in_first_perp_of_two_neighbours {T : Set FibreLabel}
    (hC : fibre T (activeUnit 0) = univ) (hNo : ¬ThreeFibrePairs T)
    (u v : FibreLabel) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (hu₁ : u.1 1 ≠ 0) (hv₁ : v.1 1 ≠ 0)
    (y z : FibreLabel) (hy : y ∈ T) (hz : z ∈ T)
    (hy₁ : y.1 1 = 0) (hz₁ : z.1 1 = 0) :
    activePairing y.1 z.1 = 0 := by
  classical
  by_contra hanti
  let a : FibreLabel := (activeUnit 0, 0)
  let b : FibreLabel := (activeUnit 0, Pi.single 0 1)
  have haa : a.1 1 = 0 := activeUnit_first_second
  have hbb : b.1 1 = 0 := activeUnit_first_second
  have hdiff (p q : FibreLabel) (hp : p.1 1 = 0) (hq : q.1 1 ≠ 0) :
      p ≠ q := fun h => hq (h ▸ hp)
  have hdiff₁ (p : FibreLabel) (hp : p.1 = activeUnit 0) : p ≠ y := by
    intro h
    have hval : activePairing y.1 z.1 = z.1 1 := by
      rw [← h, hp]
      simp [activePairing, activeUnit]
    exact hanti (hval.trans hz₁)
  have hdiff₂ (p : FibreLabel) (hp : p.1 = activeUnit 0) : p ≠ z := by
    intro h
    have hval : activePairing y.1 z.1 = y.1 1 := by
      rw [← h, hp]
      simp [activePairing, activeUnit]
    exact hanti (hval.trans hy₁)
  have hab : a ≠ b := by decide
  have hyz : y ≠ z := by
    rintro rfl
    apply hanti
    unfold activePairing
    rw [mul_comm (y.1 1) (y.1 0), mul_comm (y.1 3) (y.1 2),
      ← two_mul, add_assoc, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_mul, zero_add]
  apply hNo
  apply three_pairs_of_six_distinct a u b v y z
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨hdiff a u haa hu₁, hab, hdiff a v haa hv₁, hdiff₁ a rfl, hdiff₂ a rfl⟩,
      ⟨(hdiff b u hbb hu₁).symm, huv, (hdiff y u hy₁ hu₁).symm, (hdiff z u hz₁ hu₁).symm⟩,
      ⟨hdiff b v hbb hv₁, hdiff₁ b rfl, hdiff₂ b rfl⟩,
      ⟨(hdiff y v hy₁ hv₁).symm, (hdiff z v hz₁ hv₁).symm⟩, hyz, not_false⟩
  · exact complete_first_labels hC _
  · exact hu
  · exact complete_first_labels hC _
  · exact hv
  · exact hy
  · exact hz
  · simpa [a, activePairing, activeUnit] using hu₁
  · simpa [b, activePairing, activeUnit] using hv₁
  · exact hanti

end PauliTomography

#print axioms PauliTomography.commute_in_first_perp_of_two_neighbours
