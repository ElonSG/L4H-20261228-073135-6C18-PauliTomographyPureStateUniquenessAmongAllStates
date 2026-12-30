import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.Pigeonhole

open Finset

namespace PauliTomography

private def augmentedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 2) where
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
    (G : SimpleGraph V) (hSize : 12 ≤ Fintype.card V)
    (M : (augmentedGraph G).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ f : Fin 5 × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true)) := by
  classical
  have hMatch := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate (x : V ⊕ Fin 2) : V ⊕ Fin 2 := (hMatch x).choose
  have ha (x : V ⊕ Fin 2) : M.Adj x (mate x) := (hMatch x).choose_spec.1
  have hi : Function.Involutive mate := by
    intro x
    exact ((hMatch (mate x)).choose_spec.2 x (ha x).symm).symm
  have hn (x : V ⊕ Fin 2) : mate x ≠ x := by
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

private abbrev remainingGraph {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin 2)) :=
  ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).coe

private theorem remaining_vertices_eq {V : Type*} (G : SimpleGraph V) (u : Set (V ⊕ Fin 2)) :
    ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts = uᶜ := by
  change Set.univ \ u = uᶜ
  ext x
  simp

private theorem remaining_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 12) (u : Set (V ⊕ Fin 2)) :
    Nat.card (((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts) = 14 - u.ncard := by
  rw [remaining_vertices_eq, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_eq_fintype_card,
    Fintype.card_sum,Fintype.card_fin,hn]

private theorem remaining_has_universal_reachable {V : Type*} (G : SimpleGraph V)
    (u : Set (V ⊕ Fin 2)) (d : Fin 2) (hd : Sum.inr d ∉ u) :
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
    (G : SimpleGraph V) (hn : Fintype.card V = 12)
    (hNo : ¬ ∃ f : Fin 5 × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true))) :
    ∃ u : Set (V ⊕ Fin 2),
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
  have hBound : u.ncard ≤ 14 := by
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

private abbrev insideSet {V : Type*} (u : Set (V ⊕ Fin 2)) :=
  {x : V | Sum.inl x ∈ u}

private theorem deleted_card_relation {V : Type*} [Fintype V] (u : Set (V ⊕ Fin 2))
    (hu : ∀ d, Sum.inr d ∈ u) : u.ncard = (insideSet u).ncard + 2 := by
  classical
  let e : ((insideSet u) ⊕ Fin 2) ≃ u := {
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
    {u : Set (V ⊕ Fin 2)} (hu : ∀ d, Sum.inr d ∈ u)
    (x : ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts) :
    ∃ v : V, x.val = Sum.inl v := by
  have hMem : x.val ∉ u := (Set.ext_iff.mp (remaining_vertices_eq G u) x.val).mp x.property
  rcases h : x.val with v | d
  · exact ⟨v,rfl⟩
  · exact (hMem (h.symm ▸ hu d)).elim

private theorem remaining_not_deleted {V : Type*} {G : SimpleGraph V}
    {u : Set (V ⊕ Fin 2)}
    (w : ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u).verts) : w.val ∉ u :=
  (Set.ext_iff.mp (remaining_vertices_eq G u) w.val).mp w.property

private theorem nontrivial_component_edge {V : Type*} [Finite V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) (hsize : c.supp.ncard ≠ 1) :
    ∃ a ∈ c.supp, ∃ b ∈ c.supp, G.Adj a b := by
  classical
  obtain ⟨a,ha⟩ := c.nonempty_supp
  have hmore : ∃ b ∈ c.supp, b ≠ a := by
    by_contra! h
    apply hsize
    have hc : c.supp = {a} := by
      ext b
      exact ⟨fun hb => h b hb,fun hb => (Set.mem_singleton_iff.mp hb).symm ▸ ha⟩
    simp [hc]
  obtain ⟨b,hb,hab⟩ := hmore
  obtain ⟨walk⟩ := c.reachable_of_mem_supp ha hb
  cases walk with
  | nil => exact (hab rfl).elim
  | cons edge tail =>
    refine ⟨a,ha,_,?_,edge⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
    exact (Quot.sound edge.reachable).symm.trans ha

/-- A graph on twelve vertices without five disjoint edges has a
Tutte obstruction after adding two universal vertices. The singleton
vertices are isolated off the deleted set. Each remaining odd
component supplies an edge that has no edges to any other component. -/
theorem rankSix_exists_component_defect {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : Fintype.card V = 12)
    (hNo : ¬ ∃ f : Fin 5 × Bool ↪ V, ∀ i, G.Adj (f (i,false)) (f (i,true))) :
    ∃ (D S : Set V) (m : Nat),
      D.ncard ≤ 4 ∧ Disjoint D S ∧
      D.ncard + 4 ≤ S.ncard + m ∧ S.ncard + 3*m ≤ 12 - D.ncard ∧
      (∀ x ∈ S, ∀ y ∉ D, ¬ G.Adj x y) ∧
      ∃ f : Fin m × Bool → V, (∀ t, f t ∉ D) ∧
        (∀ i, G.Adj (f (i,false)) (f (i,true))) ∧
        ∀ i j, i ≠ j → ∀ a b, ¬ G.Adj (f (i,a)) (f (j,b)) := by
  classical
  obtain ⟨u,hu,hdefect⟩ := exists_augmented_tutte_defect G hn hNo
  let I := insideSet u
  let D := ((⊤ : (augmentedGraph G).Subgraph).deleteVerts u)
  let R := remainingGraph G u
  change u.ncard + 2 ≤ R.oddComponents.ncard at hdefect
  let _ : Fintype D.verts := Fintype.ofFinite _
  let _ := Fintype.ofFinite (SingletonComponent R)
  let _ := Fintype.ofFinite R.oddComponents
  let N := {c : R.oddComponents // c.val.supp.ncard ≠ 1}
  let _ := Fintype.ofFinite N
  have hV : Fintype.card D.verts = 14 - u.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact remaining_card G hn u
  have hU : u.ncard = I.ncard + 2 := deleted_card_relation u hu
  have hOdd : Fintype.card (SingletonComponent R) + Fintype.card N = R.oddComponents.ncard := by
    let E : {c : R.oddComponents // c.val.supp.ncard = 1} ≃ SingletonComponent R :=
      ⟨fun c => ⟨c.val.val,c.property⟩,
        fun c => ⟨⟨c.val,by change Odd c.val.supp.ncard; rw [c.property]; decide⟩,c.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [← Fintype.card_congr E,← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl (fun c : R.oddComponents => c.val.supp.ncard = 1)),
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hBound := odd_component_size_bound R
  change 3 * R.oddComponents.ncard ≤ Fintype.card D.verts +
    2 * Fintype.card (SingletonComponent R) at hBound
  have hv' : I.ncard ≤ 12 := by simpa [hn, Nat.card_eq_fintype_card] using Set.ncard_le_card I
  have hk : I.ncard ≤ 4 := by omega
  have hsize : Fintype.card (SingletonComponent R) + 3 * Fintype.card N ≤ 12 - I.ncard := by omega
  have hOrig (x : D.verts) : ∃ v : V, x.val = Sum.inl v := originalOfRemaining hu x
  choose orig hOrig using hOrig
  have hoInj : Function.Injective orig := by
    intro x y h
    exact Subtype.ext ((hOrig x).trans ((congrArg Sum.inl h).trans (hOrig y).symm))
  have hLive (x : D.verts) : orig x ∉ I := by
    change Sum.inl (orig x) ∉ u
    rw [← hOrig x]
    exact remaining_not_deleted x
  have hRel (x y : D.verts) : R.Adj x y ↔ G.Adj (orig x) (orig y) := by
    change D.Adj x.val y.val ↔ _
    rw [SimpleGraph.Subgraph.deleteVerts_adj,hOrig x,hOrig y]
    change (_ ∧ _ ∧ _ ∧ _ ∧ G.Adj (orig x) (orig y)) ↔ _
    exact ⟨fun h => h.2.2.2.2,fun h => ⟨Set.mem_univ _,hLive x,Set.mem_univ _,hLive y,h⟩⟩
  let singleton : SingletonComponent R ↪ V :=
    ⟨fun c => orig (singletonVertex c),hoInj.comp singletonVertex_inj⟩
  let S : Set V := Set.range singleton
  have hS : S.ncard = Fintype.card (SingletonComponent R) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofInjective singleton singleton.injective).symm
  have hSafe : Disjoint I S := by
    rw [Set.disjoint_left]
    rintro _ hd ⟨c,rfl⟩
    exact hLive (singletonVertex c) hd
  let m := Fintype.card N
  refine ⟨I,S,m,hk,hSafe,?_,?_,?_,?_⟩
  · dsimp [m]
    omega
  · rw [hS]
    exact hsize
  · rintro _ ⟨c,rfl⟩ y hy hadj
    let x : D.verts := ⟨Sum.inl y, (Set.ext_iff.mp (remaining_vertices_eq G u) (Sum.inl y)).mpr hy⟩
    have hEq : orig x = y := Sum.inl.inj (hOrig x).symm
    exact singletonVertex_no_adj c x ((hRel _ _).mpr (hEq.symm ▸ hadj))
  · have hEdges (i : N) : ∃ a ∈ i.val.val.supp, ∃ b ∈ i.val.val.supp, R.Adj a b :=
      nontrivial_component_edge R i.val.val i.property
    choose a ha b hb hedge using hEdges
    let index : Fin m ≃ N := (Fintype.equivFin N).symm
    let edgeEnd (i : Fin m) (side : Bool) : D.verts := if side then b (index i) else a (index i)
    have hEnd (i : Fin m) (side : Bool) : edgeEnd i side ∈ (index i).val.val.supp := by
      cases side
      · exact ha _
      · exact hb _
    refine ⟨fun t => orig (edgeEnd t.1 t.2),fun t => hLive _,fun i => (hRel _ _).mp (hedge (index i)),?_⟩
    intro i j hij sa sb h
    have hm : edgeEnd i sa ∈ (index j).val.val.supp := by
      have hs := hEnd j sb
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hs ⊢
      exact (Quot.sound ((hRel _ _).mpr h).reachable).trans hs
    have hc := SimpleGraph.ConnectedComponent.eq_of_common_vertex (hEnd i sa) hm
    exact hij (index.injective (Subtype.ext (Subtype.ext hc)))

end PauliTomography

#print axioms PauliTomography.rankSix_exists_component_defect
