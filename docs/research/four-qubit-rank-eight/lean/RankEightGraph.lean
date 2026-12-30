import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.Pigeonhole

open Finset

namespace PauliTomography

private def augmentedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 3) where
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

private theorem augmented_perfect_gives_five_pairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hSize : 13 ≤ Fintype.card V)
    (M : (augmentedGraph G).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ f : Fin 5 × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true)) := by
  classical
  have hMatch := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate (x : V ⊕ Fin 3) : V ⊕ Fin 3 := (hMatch x).choose
  have ha (x : V ⊕ Fin 3) : M.Adj x (mate x) := (hMatch x).choose_spec.1
  have hi : Function.Involutive mate := by
    intro x
    exact ((hMatch (mate x)).choose_spec.2 x (ha x).symm).symm
  have hn (x : V ⊕ Fin 3) : mate x ≠ x := by
    intro h
    have hh := M.adj_sub (ha x)
    rw [h] at hh
    exact (augmentedGraph G).loopless.irrefl x hh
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
  have hFive : 5 ≤ Fintype.card Left := by omega
  let chooseLeft : Fin 5 ↪ Left := (Fin.castLEEmb hFive).trans (Fintype.equivFin Left).symm.toEmbedding
  let edgeEnd (x : Fin 5 × Bool) : Good := if x.2 then f (chooseLeft x.1).val else (chooseLeft x.1).val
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

private abbrev remainingGraph {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin 3)) :=
  ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).coe

private theorem remaining_vertices_eq {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin 3)) :
    ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts = uᶜ := by
  change Set.univ \ u = uᶜ
  ext x
  simp

private theorem remaining_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 13) (u : Set (V ⊕ Fin 3)) :
    Nat.card (((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts) = 16 - u.ncard := by
  rw [remaining_vertices_eq, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_eq_fintype_card,
    Fintype.card_sum,Fintype.card_fin,hn]

private theorem remaining_has_universal_reachable {V : Type*} (G : SimpleGraph V)
    (u : Set (V ⊕ Fin 3)) (d : Fin 3) (hd : Sum.inr d ∉ u) :
    (remainingGraph G u).Preconnected := by
  let D := ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u)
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
      change (augmentedGraph G).Adj x.val (Sum.inr d)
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
    (G : SimpleGraph V) (hn : Fintype.card V = 13)
    (hNo : ¬ ∃ f : Fin 5 × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true))) :
    ∃ u : Set (V ⊕ Fin 3),
      (∀ d, Sum.inr d ∈ u) ∧ u.ncard + 2 ≤ (remainingGraph G u).oddComponents.ncard := by
  classical
  have hFree : ¬ ∃ M : (augmentedGraph G).Subgraph, M.IsPerfectMatching := by
    rintro ⟨M,hM⟩
    exact hNo (augmented_perfect_gives_five_pairs G hn.ge M hM)
  have ht : ¬ ∀ u, ¬(augmentedGraph G).IsTutteViolator u := fun h => hFree (SimpleGraph.tutte.mpr h)
  push Not at ht
  obtain ⟨u,hu⟩ := ht
  change u.ncard < (remainingGraph G u).oddComponents.ncard at hu
  have hVN := remaining_card G hn u
  have hParity := SimpleGraph.odd_ncard_oddComponents (remainingGraph G u)
  rw [hVN] at hParity
  have hBound : u.ncard ≤ 16 := by
    have h := Set.ncard_le_card u
    simpa only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,hn] using h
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

private abbrev SingletonComponent {V : Type*} (G : SimpleGraph V) :=
  {c : G.ConnectedComponent // c.supp.ncard = 1}

private noncomputable def singletonVertex {V : Type*} {G : SimpleGraph V}
    (c : SingletonComponent G) : V := c.val.nonempty_supp.some

private theorem singletonVertex_prop {V : Type*} {G : SimpleGraph V}
    (c : SingletonComponent G) : singletonVertex c ∈ c.val.supp := c.val.nonempty_supp.some_mem

private theorem singletonVertex_inj {V : Type*} {G : SimpleGraph V} :
    Function.Injective (singletonVertex (G := G)) := by
  intro c d he
  exact Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex
    (singletonVertex_prop c) (he.symm ▸ singletonVertex_prop d))

private theorem singletonVertex_no_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : SingletonComponent G) (w : V) : ¬ G.Adj (singletonVertex c) w := by
  intro h
  have hx := singletonVertex_prop c
  have hw : w ∈ c.val.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    exact (Quot.sound h.reachable).symm.trans hx
  have hSingle : c.val.supp.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp c.property.le
  exact h.ne (hSingle hx hw)

private theorem odd_component_size_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype (SingletonComponent G)] :
    3 * G.oddComponents.ncard ≤ Fintype.card V + 2 * Fintype.card (SingletonComponent G) := by
  classical
  let _ : Fintype (G.ConnectedComponent) := Fintype.ofFinite _
  let _ : ∀ c : G.oddComponents, Fintype c.val.supp := fun _ => Fintype.ofFinite _
  let e (x : Σ c : G.oddComponents, c.val.supp) : V := x.2.val
  have he : Function.Injective e := by
    rintro ⟨c,v⟩ ⟨d,w⟩ h
    change v.val = w.val at h
    have hcd : c = d := Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex
      v.property (h.symm ▸ w.property))
    subst d
    congr
    exact Subtype.ext h
  have hSize := Fintype.card_le_of_injective e he
  rw [Fintype.card_sigma] at hSize
  have hSize' : (∑ c : G.oddComponents, c.val.supp.ncard) ≤ Fintype.card V := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using hSize
  let weight (c : G.oddComponents) : ℕ := if c.val.supp.ncard = 1 then 1 else 0
  have hw (c : G.oddComponents) : 3 ≤ c.val.supp.ncard + 2 * weight c := by
    have ho := c.property
    change Odd c.val.supp.ncard at ho
    simp only [Nat.odd_iff] at ho
    unfold weight
    split <;> omega
  have hsum := Finset.sum_le_sum (s := (univ : Finset G.oddComponents)) (fun c _ => hw c)
  rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ,
    Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hc : Fintype.card G.oddComponents = G.oddComponents.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hwCard : (∑ c : G.oddComponents, weight c) = Fintype.card (SingletonComponent G) := by
    let f : {c : G.oddComponents // c.val.supp.ncard = 1} ≃ SingletonComponent G :=
      ⟨fun c => ⟨c.val.val,c.property⟩,
        fun c => ⟨⟨c.val, by change Odd c.val.supp.ncard; rw [c.property]; decide⟩,c.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [← Fintype.card_congr f,Fintype.card_subtype,Finset.card_filter]
  rw [hc,hwCard] at hsum
  have hmain : 3 * G.oddComponents.ncard ≤
      (∑ c : G.oddComponents, c.val.supp.ncard) + 2 * Fintype.card (SingletonComponent G) := by
    simpa only [Nat.mul_comm 3] using hsum
  exact hmain.trans (Nat.add_le_add_right hSize' _)

private abbrev insideSet {V : Type*} (u : Set (V ⊕ Fin 3)) :=
  {x : V | Sum.inl x ∈ u}

private theorem deleted_card_relation {V : Type*} [Fintype V] (u : Set (V ⊕ Fin 3))
    (hu : ∀ d, Sum.inr d ∈ u) : u.ncard = (insideSet u).ncard + 3 := by
  classical
  let e : ((insideSet u) ⊕ Fin 3) ≃ u := {
    toFun x := match x with
      | .inl v => ⟨Sum.inl v.val,v.property⟩
      | .inr d => ⟨Sum.inr d,hu d⟩
    invFun x := match x with
      | ⟨.inl v,h⟩ => .inl ⟨v,h⟩
      | ⟨.inr d,_⟩ => .inr d
    left_inv x := by cases x <;> rfl
    right_inv x := by rcases x with ⟨v | d,_⟩ <;> rfl
  }
  let _ : Fintype (insideSet u) := Fintype.ofFinite _
  let _ : Fintype u := Fintype.ofFinite _
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin] at h
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using h.symm

private theorem originalOfRemaining {V : Type*} {G : SimpleGraph V}
    {u : Set (V ⊕ Fin 3)} (hu : ∀ d, Sum.inr d ∈ u)
    (x : ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts) :
    ∃ v : V, x.val = Sum.inl v := by
  have hMem : x.val ∉ u := (Set.ext_iff.mp (remaining_vertices_eq G u) x.val).mp x.property
  rcases h : x.val with v | d
  · exact ⟨v,rfl⟩
  · exact (hMem (h.symm ▸ hu d)).elim

private theorem singleton_signature_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u : Set (V ⊕ Fin 3)} (hu : ∀ d, Sum.inr d ∈ u)
    (rows : ∀ x y, (∀ v, G.Adj x v ↔ G.Adj y v) → x = y)
    (hNon : ∀ x, ∃ y, G.Adj x y) :
    Nat.card (SingletonComponent (remainingGraph G u)) ≤ 2 ^ (insideSet u).ncard - 1 := by
  classical
  let D := ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u)
  let C := SingletonComponent (remainingGraph G u)
  let I := insideSet u
  have hV (c : C) : ∃ v : V, (singletonVertex c).val = Sum.inl v :=
    originalOfRemaining hu (singletonVertex c)
  choose vertex hvertex using hV
  have hNotMem (c : C) : vertex c ∉ I := by
    have he : (singletonVertex c).val ∉ u :=
      (Set.ext_iff.mp (remaining_vertices_eq G u) (singletonVertex c).val).mp (singletonVertex c).property
    rwa [hvertex] at he
  have hAdj (c : C) {y : V} (hy : y ∉ I) : ¬ G.Adj (vertex c) y := by
    intro h
    let x : D.verts := ⟨Sum.inl y, (Set.ext_iff.mp (remaining_vertices_eq G u) (Sum.inl y)).mpr hy⟩
    apply singletonVertex_no_adj c x
    change D.Adj (singletonVertex c).val x.val
    rw [SimpleGraph.Subgraph.deleteVerts_adj,hvertex]
    exact ⟨Set.mem_univ _,hNotMem c,Set.mem_univ _,hy,h⟩
  let signature (c : C) (v : I) : Bool := decide (G.Adj (vertex c) v.val)
  have hSig (c : C) : signature c ≠ fun _ => false := by
    obtain ⟨v,hv⟩ := hNon (vertex c)
    have hMem : v ∈ I := by by_contra h; exact hAdj c h hv
    intro h
    have he := congrFun h ⟨v,hMem⟩
    simp [signature,hv] at he
  let f (c : C) : {v : I → Bool // v ≠ fun _ => false} := ⟨signature c,hSig c⟩
  have hf : Function.Injective f := by
    intro a b h
    have hsame : signature a = signature b := congrArg Subtype.val h
    have hRow (v : V) : G.Adj (vertex a) v ↔ G.Adj (vertex b) v := by
      by_cases hv : v ∈ I
      · have he := congrFun hsame ⟨v,hv⟩
        simpa only [signature,decide_eq_decide] using he
      · exact iff_of_false (hAdj a hv) (hAdj b hv)
    have hEqual := rows (vertex a) (vertex b) hRow
    apply singletonVertex_inj
    exact Subtype.ext ((hvertex a).trans ((congrArg Sum.inl hEqual).trans (hvertex b).symm))
  let _ : Fintype I := Fintype.ofFinite _
  let _ : Fintype C := Fintype.ofFinite _
  have hBound := Fintype.card_le_of_injective f hf
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Fintype.card_fun,Fintype.card_bool,← Nat.card_eq_fintype_card (α := I),Nat.card_coe_set_eq] at hBound
  exact Nat.card_eq_fintype_card.trans_le hBound

private theorem exists_adj_outside_singleton_range {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hv : v ∉ Set.range (singletonVertex (G := G))) :
    ∃ w, G.Adj v w := by
  classical
  by_contra! h
  let c := G.connectedComponentMk v
  have he : c.supp = {v} := by
    ext w
    rw [Set.mem_singleton_iff]
    constructor
    · intro hw
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
      change G.connectedComponentMk w = G.connectedComponentMk v at hw
      by_contra hn
      have hreach := SimpleGraph.ConnectedComponent.exact hw.symm
      obtain ⟨n,hn⟩ := hreach.nonempty_neighborSet_left (Ne.symm hn)
      exact h n hn
    · rintro rfl
      exact rfl
  let x : SingletonComponent G := ⟨c,by rw [he,Set.ncard_singleton]⟩
  apply hv
  refine ⟨x,?_⟩
  have hh := singletonVertex_prop x
  change singletonVertex x ∈ c.supp at hh
  rwa [he,Set.mem_singleton_iff] at hh

/-- A thirteen-vertex graph with distinct nonzero neighbourhood rows
and no five disjoint edges has one of two induced patterns after
deleting at most four vertices. -/
theorem matching_four_distinct_row_patterns {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : Fintype.card V = 13)
    (hNo : ¬ ∃ f : Fin 5 × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true)))
    (rows : ∀ x y, (∀ v, G.Adj x v ↔ G.Adj y v) → x = y)
    (hNon : ∀ x, ∃ y, G.Adj x y) :
    (∃ A : Set V, A.ncard = 9 ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∨
    (∃ A J : Set V, A.ncard = 7 ∧ J.ncard = 3 ∧ Disjoint A J ∧
      (∀ x ∈ A, ∀ y ∈ A ∪ J, ¬ G.Adj x y) ∧
      (∀ x ∈ J, ∃ y ∈ J, G.Adj x y)) := by
  classical
  obtain ⟨u,hu,hdefect⟩ := exists_augmented_tutte_defect G hn hNo
  let D := ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u)
  let R := remainingGraph G u
  let I := insideSet u
  let _ : Fintype D.verts := Fintype.ofFinite _
  let _ : Fintype (SingletonComponent R) := Fintype.ofFinite _
  let s := Fintype.card (SingletonComponent R)
  let vcount := Fintype.card D.verts
  let o := R.oddComponents.ncard
  have hU := deleted_card_relation u hu
  change u.ncard = I.ncard + 3 at hU
  change u.ncard + 2 ≤ o at hdefect
  have hV : vcount = 16 - u.ncard := by
    unfold vcount
    rw [← Nat.card_eq_fintype_card]
    exact remaining_card G hn u
  have hB := odd_component_size_bound R
  change 3 * o ≤ vcount + 2 * s at hB
  have hS : s ≤ 2 ^ I.ncard - 1 := by
    unfold s
    rw [← Nat.card_eq_fintype_card]
    exact singleton_signature_bound G hu rows hNon
  have hle : s ≤ vcount := Fintype.card_le_of_injective singletonVertex singletonVertex_inj
  have hCard : I.ncard = 3 ∨ I.ncard = 4 := by
    have hk : I.ncard ≤ 4 := by omega
    have hcases : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2 ∨ I.ncard = 3 ∨ I.ncard = 4 := by omega
    rcases hcases with h | h | h | h | h
    all_goals first | exact Or.inl h | exact Or.inr h | rw [h] at hS; norm_num at hS; omega
  let vertices : D.verts ≃ (Iᶜ : Set V) := {
    toFun x := ⟨(originalOfRemaining hu x).choose,by
      have hx : x.val ∉ u := (Set.ext_iff.mp (remaining_vertices_eq G u) x.val).mp x.property
      rw [(originalOfRemaining hu x).choose_spec] at hx
      exact hx⟩
    invFun x := ⟨Sum.inl x.val,(Set.ext_iff.mp (remaining_vertices_eq G u) (Sum.inl x.val)).mpr x.property⟩
    left_inv x := by
      apply Subtype.ext
      exact (originalOfRemaining hu x).choose_spec.symm
    right_inv x := by
      apply Subtype.ext
      have hp := (originalOfRemaining hu
        ⟨Sum.inl x.val,(Set.ext_iff.mp (remaining_vertices_eq G u) (Sum.inl x.val)).mpr x.property⟩).choose_spec
      exact (Sum.inl.inj hp).symm
  }
  let f : D.verts → V := fun x => (vertices x).val
  have hF : Function.Injective f := Subtype.val_injective.comp vertices.injective
  have hRep (v : D.verts) : v.val = Sum.inl (f v) := (originalOfRemaining hu v).choose_spec
  have he (x y : D.verts) : R.Adj x y ↔ G.Adj (f x) (f y) := by
    change D.Adj x.val y.val ↔ _
    rw [SimpleGraph.Subgraph.deleteVerts_adj,hRep x,hRep y]
    refine ⟨fun h => h.2.2.2.2,fun h => ⟨Set.mem_univ _,(vertices x).property,
      Set.mem_univ _,(vertices y).property,h⟩⟩
  rcases hCard with h3 | h4
  · right
    have hs : s = 7 := by rw [h3] at hS; norm_num at hS; omega
    have hv : vcount = 10 := by omega
    let A := Set.range (f ∘ singletonVertex (G := R))
    let K : Set D.verts := (Set.range (singletonVertex (G := R)))ᶜ
    let J := f '' K
    have hAc : A.ncard = 7 := by
      unfold A
      rw [Set.ncard_range_of_injective (hF.comp singletonVertex_inj),Nat.card_eq_fintype_card]
      exact hs
    have hJc : J.ncard = 3 := by
      unfold J K
      rw [Set.ncard_image_of_injective _ hF,Set.ncard_compl,
        Set.ncard_range_of_injective singletonVertex_inj,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      change vcount - s = 3
      omega
    refine ⟨A,J,hAc,hJc,?_,?_,?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨c,rfl⟩ ⟨x,hx,h⟩
      exact hx ⟨c,(hF h).symm⟩
    · rintro _ ⟨c,rfl⟩ _ (⟨d,rfl⟩ | ⟨y,_,rfl⟩) h
      · exact singletonVertex_no_adj c (singletonVertex d) ((he _ _).mpr h)
      · exact singletonVertex_no_adj c y ((he _ _).mpr h)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := exists_adj_outside_singleton_range R x hx
      have hy' : y ∈ K := by
        rintro ⟨c,rfl⟩
        exact singletonVertex_no_adj c x hy.symm
      exact ⟨f y,⟨y,hy',rfl⟩,(he _ _).mp hy⟩
  · left
    have hs : s = 9 := by omega
    refine ⟨Set.range (f ∘ singletonVertex (G := R)),?_,?_⟩
    · rw [Set.ncard_range_of_injective (hF.comp singletonVertex_inj),Nat.card_eq_fintype_card]
      exact hs
    · rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ h
      exact singletonVertex_no_adj c (singletonVertex d) ((he _ _).mpr h)

end PauliTomography

#print axioms PauliTomography.matching_four_distinct_row_patterns
