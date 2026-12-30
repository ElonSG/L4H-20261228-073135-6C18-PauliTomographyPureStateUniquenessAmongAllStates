import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.Pigeonhole

open Finset

namespace PauliTomography

variable {extra k : Nat}

private def augmentedGraph {V : Type*} (extra : Nat) (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin extra) where
  Adj x y := match x,y with
    | .inl a,.inl b => G.Adj a b
    | .inr a,.inr b => a ≠ b
    | .inl _,.inr _ | .inr _,.inl _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    intro x h
    cases x
    · exact G.loopless.irrefl _ h
    · exact h rfl

private theorem augmented_perfect_gives_pairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hSize : 2*k+extra ≤ Fintype.card V)
    (M : (augmentedGraph extra G).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ f : Fin k × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true)) := by
  classical
  have hMatch := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate (x : V ⊕ Fin extra) : V ⊕ Fin extra := (hMatch x).choose
  have ha (x : V ⊕ Fin extra) : M.Adj x (mate x) := (hMatch x).choose_spec.1
  have hi : Function.Involutive mate := by
    intro x
    exact ((hMatch (mate x)).choose_spec.2 x (ha x).symm).symm
  have hn (x : V ⊕ Fin extra) : mate x ≠ x := by
    intro h
    have hh := M.adj_sub (ha x)
    rw [h] at hh
    exact (augmentedGraph extra G).loopless.irrefl x hh
  let isGood (x : V) : Prop := ∃ y : V, mate (.inl x) = .inl y
  let Good := {x : V // isGood x}
  let Bad := {x : V // ¬ isGood x}
  have hBad (x : Bad) : ∃ i, mate (.inl x.val) = Sum.inr i := by
    cases h : mate (.inl x.val) with
    | inl v => exact (x.property ⟨v,h⟩).elim
    | inr i => exact ⟨i,rfl⟩
  choose b hb using hBad
  have hbInj : Function.Injective b := by
    intro x y he
    have hh : mate (.inl x.val) = mate (.inl y.val) := (hb x).trans ((congrArg Sum.inr he).trans (hb y).symm)
    exact Subtype.ext (Sum.inl.inj (hi.injective hh))
  have hbCard := Fintype.card_le_of_injective b hbInj
  rw [Fintype.card_fin] at hbCard
  have hCard := Fintype.card_congr (Equiv.sumCompl isGood)
  rw [Fintype.card_sum] at hCard
  change Fintype.card Good + Fintype.card Bad = Fintype.card V at hCard
  have hGood (x : Good) : ∃ y : V, mate (.inl x.val) = .inl y := x.property
  choose next hNext using hGood
  let f (x : Good) : Good := ⟨next x, x.val, by rw [← hNext x,hi]⟩
  have hfi : Function.Involutive f := by
    intro x
    apply Subtype.ext
    apply Sum.inl.inj
    change Sum.inl (next (f x)) = Sum.inl x.val
    rw [← hNext (f x)]
    change mate (.inl (next x)) = .inl x.val
    rw [← hNext x,hi]
  have hfn (x : Good) : f x ≠ x := by
    intro h
    exact hn (.inl x.val) ((hNext x).trans (congrArg (fun y : Good => Sum.inl y.val) h))
  let order := Fintype.equivFin Good
  let first (x : Good) : Prop := order x < order (f x)
  let Left := {x : Good // first x}
  let Right := {x : Good // ¬ first x}
  have left_of_right (x : Right) : first (f x.val) := by
    change order (f x.val) < order (f (f x.val))
    rw [hfi]
    have hle : order (f x.val) ≤ order x.val := le_of_not_gt x.property
    exact lt_of_le_of_ne hle (fun h => hfn x.val (order.injective h))
  have right_of_left (x : Left) : ¬ first (f x.val) := by
    change ¬ order (f x.val) < order (f (f x.val))
    rw [hfi]
    exact not_lt_of_gt x.property
  let fl : Left ≃ Right :=
    ⟨fun x => ⟨f x.val,right_of_left x⟩,fun x => ⟨f x.val,left_of_right x⟩,
      fun x => Subtype.ext (hfi x.val),fun x => Subtype.ext (hfi x.val)⟩
  have hh := Fintype.card_congr (Equiv.sumCompl first)
  rw [Fintype.card_sum] at hh
  change Fintype.card Left + Fintype.card Right = Fintype.card Good at hh
  have hEq := Fintype.card_congr fl
  have hCount : k ≤ Fintype.card Left := by omega
  let chooseLeft : Fin k ↪ Left := (Fin.castLEEmb hCount).trans (Fintype.equivFin Left).symm.toEmbedding
  let edgeEnd (x : Fin k × Bool) : Good := if x.2 then f (chooseLeft x.1).val else (chooseLeft x.1).val
  have heInj : Function.Injective edgeEnd := by
    rintro ⟨i,a⟩ ⟨j,b'⟩ he
    cases a <;> cases b'
    · have h : i = j := chooseLeft.injective (Subtype.ext he)
      exact Prod.ext h rfl
    · have hp : first (chooseLeft i).val := (chooseLeft i).property
      change (chooseLeft i).val = f (chooseLeft j).val at he
      exact (right_of_left (chooseLeft j) (he ▸ hp)).elim
    · have hp : first (chooseLeft j).val := (chooseLeft j).property
      change f (chooseLeft i).val = (chooseLeft j).val at he
      exact (right_of_left (chooseLeft i) (he.symm ▸ hp)).elim
    · have h : i = j := chooseLeft.injective (Subtype.ext (hfi.injective he))
      exact Prod.ext h rfl
  refine ⟨⟨fun x => (edgeEnd x).val,Subtype.val_injective.comp heInj⟩,?_⟩
  intro i
  let x := (chooseLeft i).val
  have h := ha (.inl x.val)
  rw [hNext x] at h
  exact M.adj_sub h

private abbrev remainingGraph {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin extra)) :=
  ((⊤ : (augmentedGraph extra G).Subgraph).deleteVerts u).coe

private theorem remaining_vertices_eq {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin extra)) :
    ((⊤ : (augmentedGraph extra G).Subgraph).deleteVerts u).verts = uᶜ := by
  change Set.univ \ u = uᶜ
  ext x
  simp

private theorem remaining_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 2*k+extra) (u : Set (V ⊕ Fin extra)) :
    Nat.card (((⊤ : (augmentedGraph extra G).Subgraph).deleteVerts u).verts) = 2*(k+extra) - u.ncard := by
  rw [remaining_vertices_eq, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_eq_fintype_card,
    Fintype.card_sum,Fintype.card_fin,hn]
  omega

private theorem remaining_has_universal_reachable {V : Type*} (G : SimpleGraph V)
    (u : Set (V ⊕ Fin extra)) (d : Fin extra) (hd : Sum.inr d ∉ u) :
    (remainingGraph G u).Preconnected := by
  let D := ((⊤ : (augmentedGraph extra G).Subgraph).deleteVerts u)
  let a : D.verts := ⟨Sum.inr d, (remaining_vertices_eq G u).symm ▸ hd⟩
  have ha (x : D.verts) : (remainingGraph G u).Reachable x a := by
    by_cases hx : x = a
    · subst x
      exact SimpleGraph.Reachable.refl a
    · apply SimpleGraph.Adj.reachable
      change D.Adj x.val a.val
      rw [SimpleGraph.Subgraph.deleteVerts_adj]
      have hMem : x.val ∉ u := (Set.ext_iff.mp (remaining_vertices_eq G u) x.val).mp x.property
      refine ⟨Set.mem_univ _,hMem,Set.mem_univ _,hd,?_⟩
      change (augmentedGraph extra G).Adj x.val (Sum.inr d)
      rcases h : x.val with v | i
      · trivial
      · change i ≠ d
        intro hi
        subst i
        exact hx (Subtype.ext h)
  exact fun x y => (ha x).trans (ha y).symm

private theorem preconnected_odd_components_le_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (h : G.Preconnected) : G.oddComponents.ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff_subsingleton]
  intro c _ d _
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h a =>
    induction d using SimpleGraph.ConnectedComponent.ind with
    | h b => exact Quot.sound (h a b)

private theorem exists_augmented_tutte_defect {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : Fintype.card V = 2*k+extra)
    (hNo : ¬ ∃ f : Fin k × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true))) :
    ∃ u : Set (V ⊕ Fin extra),
      (∀ d, Sum.inr d ∈ u) ∧ u.ncard + 2 ≤ (remainingGraph G u).oddComponents.ncard := by
  classical
  have hFree : ¬ ∃ M : (augmentedGraph extra G).Subgraph, M.IsPerfectMatching := by
    rintro ⟨M,hM⟩
    exact hNo (augmented_perfect_gives_pairs G hn.ge M hM)
  have ht : ¬ ∀ u, ¬(augmentedGraph extra G).IsTutteViolator u := fun h => hFree (SimpleGraph.tutte.mpr h)
  push Not at ht
  obtain ⟨u,hu⟩ := ht
  change u.ncard < (remainingGraph G u).oddComponents.ncard at hu
  have hVN := remaining_card (k := k) G hn u
  have hParity := SimpleGraph.odd_ncard_oddComponents (remainingGraph G u)
  rw [hVN] at hParity
  have hBound : u.ncard ≤ 2*(k+extra) := by
    have h := Set.ncard_le_card u
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,hn] at h
    omega
  have hup : u.ncard + 2 ≤ (remainingGraph G u).oddComponents.ncard := by
    by_contra! h
    have he : (remainingGraph G u).oddComponents.ncard = u.ncard + 1 := by omega
    rw [he] at hParity
    simp only [Nat.odd_iff] at hParity
    omega
  refine ⟨u,fun d => ?_,hup⟩
  by_contra h
  have hn := preconnected_odd_components_le_one _ (remaining_has_universal_reachable G u d h)
  omega


private def originalDeleteSet {V : Type*} (u : Set (V ⊕ Fin extra)) : Set V :=
  {x : V | Sum.inl x ∈ u}

private theorem deleted_card_relation {V : Type*} [Fintype V] (u : Set (V ⊕ Fin extra))
    (hu : ∀ d, Sum.inr d ∈ u) : u.ncard = (originalDeleteSet u).ncard + extra := by
  classical
  let e : ((originalDeleteSet u) ⊕ Fin extra) ≃ u := {
    toFun x := match x with
      | .inl v => ⟨Sum.inl v.val,v.property⟩
      | .inr d => ⟨Sum.inr d,hu d⟩
    invFun x := match x with
      | ⟨.inl v,h⟩ => .inl ⟨v,h⟩
      | ⟨.inr d,_⟩ => .inr d
    left_inv x := by cases x <;> rfl
    right_inv x := by rcases x with ⟨v | d,_⟩ <;> rfl
  }
  let _ : Fintype (originalDeleteSet u) := Fintype.ofFinite _
  let _ : Fintype u := Fintype.ofFinite _
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin] at h
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using h.symm

private noncomputable def remaining_induce_iso {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin extra))
    (hu : ∀ d, Sum.inr d ∈ u) :
    G.induce ((originalDeleteSet u)ᶜ) ≃g remainingGraph G u := by
  classical
  let D := ((⊤ : (augmentedGraph extra G).Subgraph).deleteVerts u)
  have hLeft (v : D.verts) : ∃ x : V, v.val = Sum.inl x := by
    have hLive : v.val ∉ u :=
      (Set.ext_iff.mp (remaining_vertices_eq G u) v.val).mp v.property
    rcases hv : v.val with x | y
    · exact ⟨x,rfl⟩
    · exact (hLive (hv.symm ▸ hu y)).elim
  let E : ((originalDeleteSet u)ᶜ : Set V) ≃ D.verts := {
    toFun x := ⟨Sum.inl x.val,(Set.ext_iff.mp (remaining_vertices_eq G u) (Sum.inl x.val)).mpr x.property⟩
    invFun v := ⟨(hLeft v).choose,fun hd =>
      ((Set.ext_iff.mp (remaining_vertices_eq G u) v.val).mp v.property) ((hLeft v).choose_spec.symm ▸ hd)⟩
    left_inv x := by
      apply Subtype.ext
      let v : D.verts := ⟨Sum.inl x.val,
        (Set.ext_iff.mp (remaining_vertices_eq G u) (Sum.inl x.val)).mpr x.property⟩
      have h := (hLeft v).choose_spec
      change Sum.inl x.val = Sum.inl (hLeft v).choose at h
      exact (Sum.inl.inj h).symm
    right_inv v := Subtype.ext (hLeft v).choose_spec.symm
  }
  refine ⟨E,fun {a b} => ?_⟩
  change D.Adj (Sum.inl a.val) (Sum.inl b.val) ↔ G.Adj a.val b.val
  rw [SimpleGraph.Subgraph.deleteVerts_adj]
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨Set.mem_univ _,a.property,Set.mem_univ _,b.property,h⟩⟩

/-- If a graph on (2k + a) vertices has no k disjoint edges, then
deleting a set D leaves at least |D|+a+2 odd components. -/
theorem matching_tutte_deficiency {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hSize : Fintype.card V = 2*k+extra)
    (hNo : ¬ ∃ f : Fin k × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true))) :
    ∃ D : Set V, D.ncard + extra + 2 ≤ (G.induce Dᶜ).oddComponents.ncard := by
  classical
  obtain ⟨u,hu,hO⟩ := exists_augmented_tutte_defect (k := k) (extra := extra) G hSize hNo
  let D := originalDeleteSet u
  have hCard : u.ncard = D.ncard + extra := deleted_card_relation u hu
  let E := remaining_induce_iso G u hu
  have hEq : (G.induce Dᶜ).oddComponents.ncard = (remainingGraph G u).oddComponents.ncard := by
    apply Set.ncard_congr' (E.connectedComponentEquiv.subtypeEquiv ?_)
    intro c
    change Odd c.supp.ncard ↔ Odd (E.connectedComponentEquiv c).supp.ncard
    rw [Set.ncard_congr' (c.isoEquivSupp E)]
  exact ⟨D,by rw [hEq,← hCard]; exact hO⟩

end PauliTomography

#print axioms PauliTomography.matching_tutte_deficiency
