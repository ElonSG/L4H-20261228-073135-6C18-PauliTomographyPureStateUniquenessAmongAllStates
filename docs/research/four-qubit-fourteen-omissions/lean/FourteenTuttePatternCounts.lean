import Mathlib.Tactic

namespace PauliTomography

/-- Numeric consequences of the Tutte and symplectic dimension bounds
for a rank-eight graph on fourteen vertices. In each tuple, the
entries count deleted vertices, singletons, all nonsingleton components,
and odd nonsingleton components. -/
theorem fourteen_tutte_pattern_counts (d s m q r : ℕ)
    (hD : d ≤ 14) (hOdd : d+4 ≤ s+q) (hComponents : q ≤ m)
    (hParity : (s+q)%2 = (14-d)%2)
    (hSize : s+2*m+q ≤ 14-d) (hAllSingleton : m = 0 → s = 14-d)
    (hRows : s ≤ 2^d-1) (hDimension : r+m ≤ 4) (hLabels : s ≤ 2^r-1)
    (hNoFull : ¬ (d=0 ∧ s=0 ∧ m=4)) :
    (d,s,m,q) ∈ ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(4,10,0,0),(5,9,0,0)] :
      List (ℕ × ℕ × ℕ × ℕ)) := by
  have hd : d ≤ 5 := by omega
  have hr : r ≤ 4 := by omega
  have h0 : d ≠ 0 := by
    intro h
    rw [h] at hRows
    norm_num at hRows
    exact hNoFull ⟨h,by omega,by omega⟩
  have h1 : d ≠ 1 := by
    intro h
    rw [h] at hRows
    norm_num at hRows
    have hs : s = 1 := by omega
    have hR : r ≥ 1 := by
      by_contra! hz
      have he : r = 0 := by omega
      rw [he] at hLabels
      norm_num at hLabels
      omega
    omega
  have h2 : d ≠ 2 := by
    intro h
    rw [h] at hRows
    norm_num at hRows
    have hs : s = 3 := by omega
    have hR : r ≥ 2 := by
      by_contra! hz
      have he : r = 0 ∨ r = 1 := by omega
      rcases he with he | he <;> rw [he] at hLabels <;> norm_num at hLabels <;> omega
    omega
  have hR (hs : 4 ≤ s) : 3 ≤ r := by
    by_contra! h
    have he : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases he with he | he | he <;> rw [he] at hLabels <;> norm_num at hLabels <;> omega
  have hCases : d = 3 ∨ d = 4 ∨ d = 5 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases hCases with hd | hd | hd
  · have hr := hR (by omega)
    have hm : m ≠ 0 := by
      intro h
      have hs := hAllSingleton h
      rw [hd] at hRows
      norm_num at hRows
      omega
    rw [hd] at hRows
    norm_num at hRows
    by_cases hq : q = 0
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  · have hr := hR (by omega)
    by_cases hm : m = 0
    · have hs := hAllSingleton hm
      exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · have he : r = 3 := by omega
      rw [he] at hLabels
      norm_num at hLabels
      exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

end PauliTomography

#print axioms PauliTomography.fourteen_tutte_pattern_counts
