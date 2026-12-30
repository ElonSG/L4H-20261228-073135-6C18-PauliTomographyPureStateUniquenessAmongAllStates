import TutteComponentCounts
import FourteenTuttePatternCounts
import OrthogonalMatchingDimension
import Mathlib.FieldTheory.Finiteness

open Finset Module
open LinearMap (BilinForm)

namespace PauliTomography

private theorem nonzero_vector_count {X V : Type*} [Finite X] [Finite V] [AddCommGroup V]
    [Module (ZMod 2) V] (W : Submodule (ZMod 2) V) (f : X ↪ V)
    (hW : ∀ x, f x ∈ W) (h0 : ∀ x, f x ≠ 0) :
    Nat.card X ≤ 2 ^ finrank (ZMod 2) W - 1 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype W := Fintype.ofFinite W
  let g (x : X) : {w : W // w ≠ 0} :=
    ⟨⟨f x,hW x⟩,fun h => h0 x (congrArg Subtype.val h)⟩
  have hg : Function.Injective g :=
    fun x y h => f.injective (congrArg (fun z : {w : W // w ≠ 0} => z.val.val) h)
  have hc := Fintype.card_le_of_injective g hg
  rw [← Nat.card_eq_fintype_card (α := X), Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at hc
  exact hc

private theorem singleton_graph_rows_bound {X : Type*} [Finite X]
    (G : SimpleGraph X) (D : Set X)
    (hRows : ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y)
    (hNon : ∀ x, ∃ z, G.Adj x z) :
    (singletonComponents (G.induce Dᶜ)).ncard ≤ 2 ^ D.ncard - 1 := by
  classical
  let R := G.induce Dᶜ
  let S := singletonComponents R
  let x (c : S) : X := (singletonComponentVertex c).val
  have hNo (c : S) (y : X) (hy : y ∉ D) : ¬ G.Adj (x c) y :=
    fun h => singletonComponentVertex_no_adj c ⟨y,hy⟩ h
  let g (c : S) (d : D) : Bool := decide (G.Adj (x c) d.val)
  have hg (c : S) : g c ≠ fun _ => false := by
    obtain ⟨z,hz⟩ := hNon (x c)
    have hd : z ∈ D := by by_contra h; exact hNo c z h hz
    intro h
    have he := congrFun h ⟨z,hd⟩
    simp [g,hz] at he
  let e (c : S) : {m : D → Bool // m ≠ fun _ => false} := ⟨g c,hg c⟩
  have he : Function.Injective e := by
    intro a b h
    have hf : g a = g b := congrArg Subtype.val h
    have hX : x a = x b := hRows _ _ (fun z => by
      by_cases hd : z ∈ D
      · simpa only [g,decide_eq_decide] using congrFun hf ⟨z,hd⟩
      · exact iff_of_false (hNo a z hd) (hNo b z hd))
    exact singletonComponentVertex_injective (Subtype.ext hX)
  let _ : Fintype D := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  have hBound := Fintype.card_le_of_injective e he
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_bool,
    ← Nat.card_eq_fintype_card (α := D),Nat.card_coe_set_eq] at hBound
  exact Nat.card_coe_set_eq S ▸ (Nat.card_eq_fintype_card.trans_le hBound)

private theorem nonsingleton_orthogonal_dimension {X V : Type*}
    [Finite X] [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (G : SimpleGraph X) (B : BilinForm (ZMod 2) V)
    (hB : B.Nondegenerate) (hSym : B.IsSymm) (hAlt : ∀ x, B x x = 0)
    (f : X → V) (hAdj : ∀ x y, G.Adj x y ↔ B (f x) (f y) ≠ 0)
    (I : Set G.ConnectedComponent) (hI : I ⊆ nonsingletonComponents G)
    (W : Submodule (ZMod 2) V)
    (hOrth : ∀ c ∈ I, ∀ x ∈ c.supp, f x ∈ B.orthogonal W) :
    finrank (ZMod 2) W + 2*I.ncard ≤ finrank (ZMod 2) V ∧
      (W ≤ B.orthogonal W → 2*(finrank (ZMod 2) W+I.ncard) ≤ finrank (ZMod 2) V) := by
  classical
  let _ : Fintype I := Fintype.ofFinite _
  let m := Fintype.card I
  let index : Fin m ≃ I := (Fintype.equivFin I).symm
  have hE (i : Fin m) :
      ∃ a ∈ (index i).val.supp, ∃ b ∈ (index i).val.supp, G.Adj a b :=
    nonsingletonComponent_edge G ⟨(index i).val,hI (index i).property⟩
  choose a ha b hb hE using hE
  let endpoints (i : Fin m) (side : Bool) := if side then b i else a i
  have hMem (i : Fin m) (side : Bool) : endpoints i side ∈ (index i).val.supp := by
    cases side
    · exact ha i
    · exact hb i
  have hBdim := orthogonal_matching_dimension B hB hSym hAlt W m
    (fun i => f (endpoints i.1 i.2))
    (fun i => hOrth _ (index i.1).property _ (hMem i.1 i.2))
    (fun i => (hAdj _ _).mp (hE i)) (fun i j hij s t => ?_)
  · simpa only [m,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using hBdim
  · have hDiff : (index i).val ≠ (index j).val :=
      fun h => hij (index.injective (Subtype.ext h))
    exact not_ne_iff.mp (fun h => distinct_components_no_adj hDiff _ _ (hMem i s) (hMem j t)
      ((hAdj _ _).mpr h))

/-- A rank-eight binary symplectic graph on fourteen nonzero labels
without six disjoint edges has one of five possible Tutte patterns.
The tuple records deletions, singletons, nonsingleton components,
and odd nonsingleton components. -/
theorem fourteen_symplectic_graph_patterns {X V : Type*} [Fintype X] [Finite V]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (G : SimpleGraph X) (hC : Fintype.card X = 14)
    (B : BilinForm (ZMod 2) V) (hB : B.Nondegenerate) (hSym : B.IsSymm)
    (hAlt : ∀ x, B x x = 0) (hRank : finrank (ZMod 2) V = 8)
    (f : X ↪ V) (h0 : ∀ x, f x ≠ 0) (hAdj : ∀ x y, G.Adj x y ↔ B (f x) (f y) ≠ 0)
    (hRows : ∀ x y, (∀ z, G.Adj x z ↔ G.Adj y z) → x = y)
    (hNon : ∀ x, ∃ z, G.Adj x z)
    (hNo : ¬ ∃ g : Fin 6 × Bool ↪ X, ∀ i, G.Adj (g (i,false)) (g (i,true))) :
    ∃ D : Set X,
      let R := G.induce Dᶜ
      (D.ncard,(singletonComponents R).ncard,(nonsingletonComponents R).ncard,
        (oddNonsingletonComponents R).ncard) ∈
        ([(3,6,1,1),(3,7,1,0),(4,7,1,1),(4,10,0,0),(5,9,0,0)] :
          List (ℕ × ℕ × ℕ × ℕ)) := by
  classical
  obtain ⟨D,hDef⟩ := matching_tutte_deficiency (k := 6) (extra := 2) G hC hNo
  let R := G.induce Dᶜ
  let d := D.ncard
  let S := singletonComponents R
  let N := nonsingletonComponents R
  let O := oddNonsingletonComponents R
  let live : Set X := Dᶜ
  let _ : Fintype live := Fintype.ofFinite _
  let _ : Fintype R.ConnectedComponent := Fintype.ofFinite _
  let v : live ↪ V := (⟨Subtype.val,Subtype.val_injective⟩ : live ↪ X).trans f
  have hadj (x y : live) : R.Adj x y ↔ B (v x) (v y) ≠ 0 := hAdj x.val y.val
  let w : S ↪ V := ⟨fun c => v (singletonComponentVertex c),
    v.injective.comp singletonComponentVertex_injective⟩
  let W := Submodule.span (ZMod 2) (Set.range w)
  have hW (c : S) : w c ∈ W := Submodule.subset_span ⟨c,rfl⟩
  have hOrtho (x : live) : v x ∈ B.orthogonal W := by
    rw [BilinForm.mem_orthogonal_iff]
    intro y hy
    have hKer : W ≤ LinearMap.ker (B.flip (v x)) := Submodule.span_le.mpr (by
      rintro _ ⟨c,rfl⟩
      exact not_ne_iff.mp (fun h => singletonComponentVertex_no_adj c x ((hadj _ _).mpr h)))
    exact hKer hy
  have hIso : W ≤ B.orthogonal W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact hOrtho _
  have hDim := (nonsingleton_orthogonal_dimension R B hB hSym hAlt v hadj N le_rfl W
    (fun _ _ x _ => hOrtho x)).2 hIso
  rw [hRank] at hDim
  have hLabels : S.ncard ≤ 2 ^ finrank (ZMod 2) W - 1 := by
    rw [← Nat.card_coe_set_eq]
    exact nonzero_vector_count W w hW (fun c => h0 (singletonComponentVertex c).val)
  have hRows' : S.ncard ≤ 2 ^ d - 1 := singleton_graph_rows_bound G D hRows hNon
  have hLive : Fintype.card live = 14-d := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_compl,Nat.card_eq_fintype_card,hC]
  have hD : d ≤ 14 := by
    simpa only [d,Nat.card_eq_fintype_card,hC] using Set.ncard_le_card D
  have hOdd : d+4 ≤ S.ncard+O.ncard := by
    change d+2+2 ≤ R.oddComponents.ncard at hDef
    rw [oddComponentCard_add] at hDef
    exact hDef
  have hSize : S.ncard + 2*N.ncard + O.ncard ≤ 14-d := by
    rw [← hLive]
    exact component_sizes_bound R
  have hAll (hn : N.ncard = 0) : S.ncard = 14-d := (all_singleton_card R hn).trans hLive
  have hON : O.ncard ≤ N.ncard := Set.ncard_le_ncard Set.inter_subset_right
  have hParity : (S.ncard+O.ncard)%2 = (14-d)%2 := by
    have hh := SimpleGraph.odd_ncard_oddComponents R
    rw [oddComponentCard_add, Nat.card_eq_fintype_card,hLive] at hh
    change Odd (S.ncard+O.ncard) ↔ Odd (14-d) at hh
    simp only [Nat.odd_iff] at hh
    omega
  have hNoFull : ¬ (d=0 ∧ S.ncard=0 ∧ N.ncard=4) := by
    rintro ⟨hd,hs,hn⟩
    have hSnone : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hs
    have hNall (c : R.ConnectedComponent) : c ∈ N := by
      intro h
      change c ∈ S at h
      rw [hSnone] at h
      exact h
    have hCard (c : R.ConnectedComponent) : c.supp.ncard ≤ 3 := by
      let I := N \ {c}
      have hI : I ⊆ N := Set.sdiff_subset
      have hIsize : I.ncard = 3 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (hNall c)),hn,Set.ncard_singleton]
      let Z := Submodule.span (ZMod 2) (Set.range fun x : c.supp => v x.val)
      have hComm (t : R.ConnectedComponent) (ht : t ∈ I) (x : live) (hx : x ∈ t.supp) :
          v x ∈ B.orthogonal Z := by
        rw [BilinForm.mem_orthogonal_iff]
        intro y hy
        have hDifferent : c ≠ t := fun h => ht.2 (h ▸ Set.mem_singleton c)
        have hZ : Z ≤ LinearMap.ker (B.flip (v x)) := Submodule.span_le.mpr (by
          rintro _ ⟨z,rfl⟩
          exact not_ne_iff.mp (fun h => distinct_components_no_adj hDifferent _ _ z.property hx
            ((hadj _ _).mpr h)))
        exact hZ hy
      have hDim' := (nonsingleton_orthogonal_dimension R B hB hSym hAlt v hadj I hI Z hComm).1
      rw [hIsize,hRank] at hDim'
      have hBound : finrank (ZMod 2) Z ≤ 2 := by omega
      let g : c.supp ↪ V := (⟨Subtype.val,Subtype.val_injective⟩ : c.supp ↪ live).trans v
      have hNum : c.supp.ncard ≤ 2 ^ finrank (ZMod 2) Z - 1 := by
        rw [← Nat.card_coe_set_eq]
        refine nonzero_vector_count Z g (fun x => Submodule.subset_span ⟨x,rfl⟩) (fun x => h0 x.val.val)
      have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hBound
      omega
    have hAllN : N = Set.univ := by ext c; exact iff_of_true (hNall c) (Set.mem_univ c)
    have hNcard : Fintype.card R.ConnectedComponent = 4 := by
      rw [hAllN,Set.ncard_univ,Nat.card_eq_fintype_card] at hn
      exact hn
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset R.ConnectedComponent))
      (fun c _ => hCard c)
    rw [component_sum_card,Finset.sum_const,Finset.card_univ,hNcard,hLive,hd] at hSum
    norm_num at hSum
  refine ⟨D,fourteen_tutte_pattern_counts d S.ncard N.ncard O.ncard (finrank (ZMod 2) W)
    hD hOdd hON hParity hSize hAll hRows' ?_ hLabels hNoFull⟩
  omega

end PauliTomography

#print axioms PauliTomography.fourteen_symplectic_graph_patterns
