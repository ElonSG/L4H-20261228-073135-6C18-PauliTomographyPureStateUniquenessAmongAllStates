import MatchingTutteDeficiency

open Finset

namespace PauliTomography

def singletonComponents {V : Type*} (G : SimpleGraph V) : Set G.ConnectedComponent :=
  {c | c.supp.ncard = 1}

def nonsingletonComponents {V : Type*} (G : SimpleGraph V) : Set G.ConnectedComponent :=
  (singletonComponents G)ᶜ

def oddNonsingletonComponents {V : Type*} (G : SimpleGraph V) : Set G.ConnectedComponent :=
  G.oddComponents ∩ nonsingletonComponents G

noncomputable def singletonComponentVertex {V : Type*} {G : SimpleGraph V}
    (c : singletonComponents G) : V := c.val.nonempty_supp.some

theorem singletonComponentVertex_mem {V : Type*} {G : SimpleGraph V}
    (c : singletonComponents G) : singletonComponentVertex c ∈ c.val.supp :=
  c.val.nonempty_supp.some_mem

theorem singletonComponentVertex_injective {V : Type*} {G : SimpleGraph V} :
    Function.Injective (singletonComponentVertex (G := G)) := by
  intro c d he
  exact Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex
    (singletonComponentVertex_mem c) (he.symm ▸ singletonComponentVertex_mem d))

theorem singletonComponentVertex_no_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : singletonComponents G) (w : V) : ¬ G.Adj (singletonComponentVertex c) w := by
  intro h
  have hx := singletonComponentVertex_mem c
  have hw : w ∈ c.val.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    exact (Quot.sound h.reachable).symm.trans hx
  exact h.ne (Set.ncard_le_one_iff_subsingleton.mp c.property.le hx hw)

theorem nonsingletonComponent_edge {V : Type*} [Finite V] (G : SimpleGraph V)
    (c : nonsingletonComponents G) :
    ∃ a ∈ c.val.supp, ∃ b ∈ c.val.supp, G.Adj a b := by
  classical
  obtain ⟨a,ha⟩ := c.val.nonempty_supp
  have hmore : ∃ b ∈ c.val.supp, b ≠ a := by
    by_contra! h
    apply c.property
    change c.val.supp.ncard = 1
    have hc : c.val.supp = {a} := by
      ext b
      exact ⟨fun hb => h b hb,fun hb => (Set.mem_singleton_iff.mp hb).symm ▸ ha⟩
    simp [hc]
  obtain ⟨b,hb,hab⟩ := hmore
  obtain ⟨walk⟩ := c.val.reachable_of_mem_supp ha hb
  cases walk with
  | nil => exact (hab rfl).elim
  | cons edge tail =>
    refine ⟨a,ha,_,?_,edge⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
    exact (Quot.sound edge.reachable).symm.trans ha

theorem distinct_components_no_adj {V : Type*} {G : SimpleGraph V}
    {c d : G.ConnectedComponent} (hcd : c ≠ d) (x y : V) (hx : x ∈ c.supp) (hy : y ∈ d.supp) :
    ¬ G.Adj x y := by
  intro h
  apply hcd
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
  exact hx.symm.trans ((Quot.sound h.reachable).trans hy)

private noncomputable def componentSigmaEquiv {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.supp) ≃ V where
  toFun q := q.2.val
  invFun v := ⟨G.connectedComponentMk v,⟨v,rfl⟩⟩
  left_inv := by
    rintro ⟨c,⟨v,hv⟩⟩
    have h := (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv
    subst c
    rfl
  right_inv := fun _ => rfl

theorem component_sum_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    (∑ c : G.ConnectedComponent, c.supp.ncard) = Fintype.card V := by
  classical
  let _ : ∀ c : G.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
  have h := Fintype.card_congr (componentSigmaEquiv G)
  rw [Fintype.card_sigma] at h
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using h

theorem oddComponentCard_add {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.oddComponents.ncard = (singletonComponents G).ncard + (oddNonsingletonComponents G).ncard := by
  have hS : singletonComponents G ⊆ G.oddComponents := by
    intro c hc
    change Odd c.supp.ncard
    change c.supp.ncard = 1 at hc
    rw [hc]
    decide
  have hEq : singletonComponents G ∪ oddNonsingletonComponents G = G.oddComponents := by
    rw [oddNonsingletonComponents, nonsingletonComponents]
    ext c
    constructor
    · rintro (h | h)
      · exact hS h
      · exact h.1
    · intro h
      by_cases hS : c ∈ singletonComponents G
      · exact Or.inl hS
      · exact Or.inr ⟨h,hS⟩
  have hDis : Disjoint (singletonComponents G) (oddNonsingletonComponents G) :=
    Set.disjoint_left.mpr (fun _ hs h => h.2 hs)
  rw [← hEq,Set.ncard_union_eq hDis]

theorem component_sizes_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (singletonComponents G).ncard + 2*(nonsingletonComponents G).ncard +
      (oddNonsingletonComponents G).ncard ≤ Fintype.card V := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let S := singletonComponents G
  let N := nonsingletonComponents G
  let O := oddNonsingletonComponents G
  let w (T : Set G.ConnectedComponent) (c : G.ConnectedComponent) : Nat := if c ∈ T then 1 else 0
  have hc (c : G.ConnectedComponent) : w S c + 2*w N c + w O c ≤ c.supp.ncard := by
    have hp : 0 < c.supp.ncard := (Set.ncard_pos (Set.toFinite c.supp)).mpr c.nonempty_supp
    by_cases h : c ∈ S
    · have hn : c ∉ N := fun hn => hn h
      have ho : c ∉ O := fun ho => hn ho.2
      have he : c.supp.ncard = 1 := h
      simp [w,h,hn,ho,he]
    · have hn : c ∈ N := h
      have hne : c.supp.ncard ≠ 1 := h
      by_cases ho : c ∈ O
      · have he : Odd c.supp.ncard := ho.1
        simp only [Nat.odd_iff] at he
        simp only [w,ite_eq_right h,ite_eq_left hn,ite_eq_left ho]
        omega
      · simp only [w,ite_eq_right h,ite_eq_left hn,ite_eq_right ho]
        omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G.ConnectedComponent)) (fun c _ => hc c)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,component_sum_card] at hsum
  have hw (T : Set G.ConnectedComponent) : (∑ c, w T c) = T.ncard := by
    rw [← Finset.card_filter]
    have hFilter : ((Finset.univ : Finset G.ConnectedComponent).filter fun c => c ∈ T).card = T.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c
      simp
    exact hFilter
  simpa only [hw] using hsum

theorem all_singleton_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : (nonsingletonComponents G).ncard = 0) :
    (singletonComponents G).ncard = Fintype.card V := by
  classical
  have he : nonsingletonComponents G = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite (nonsingletonComponents G))).mp h
  have hS : singletonComponents G = Set.univ := by
    ext c
    simp only [Set.mem_univ,iff_true]
    by_contra hnc
    have h : c ∈ nonsingletonComponents G := hnc
    rw [he] at h
    exact h
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hCard := component_sum_card G
  have hSize (c : G.ConnectedComponent) : c.supp.ncard = 1 := by
    have hc : c ∈ singletonComponents G := by rw [hS]; trivial
    exact hc
  simp only [hSize,Finset.sum_const_nat,Finset.card_univ,mul_one] at hCard
  rwa [hS,Set.ncard_univ,Nat.card_eq_fintype_card]

end PauliTomography

#print axioms PauliTomography.component_sizes_bound
