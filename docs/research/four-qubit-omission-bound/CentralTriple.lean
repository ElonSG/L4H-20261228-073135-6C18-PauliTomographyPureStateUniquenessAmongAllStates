import AmbientCentralPair

open Matrix Finset

namespace PauliTomography

private theorem reduced_range_finrank_le_codomain
    {M M' : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup M'] [Module (ZMod 2) M'] [Module.Finite (ZMod 2) M']
    (f : M →ₗ[ZMod 2] M') :
    Module.finrank (ZMod 2) (LinearMap.range f) ≤ Module.finrank (ZMod 2) M' :=
  (LinearMap.range f).finrank_le

/-- A commuting independent pair in a space of dimension at least five
can be extended by a direction orthogonal to both. -/
theorem exists_third_of_dim_five {n : ℕ} (V : Submodule (ZMod 2) (BinaryPauli n))
    (hd : 5 ≤ Module.finrank (ZMod 2) V)
    (a b : BinaryPauli n) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ c ∈ V, c ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ c ≠ a + b ∧
      frozenBinaryPairing a c = 0 ∧ frozenBinaryPairing b c = 0 := by
  classical
  let F := ((binaryPairingLinear a).comp V.subtype).prod ((binaryPairingLinear b).comp V.subtype)
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker F) ≥ 3 := by
    have h := reduced_range_finrank_le_codomain F
    have hf : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by simp [Module.finrank_prod]
    have hm := F.finrank_range_add_finrank_ker
    omega
  let K := LinearMap.ker F
  let C := Submodule.span (ZMod 2) ({⟨a,ha⟩,⟨b,hb⟩} : Set V)
  have hC : Module.finrank (ZMod 2) C ≤ 2 := by
    let s : Finset V := {⟨a,ha⟩,⟨b,hb⟩}
    have hs : s.card ≤ 2 := by
      simpa only [s, Finset.card_singleton] using (Finset.card_insert_le ⟨a,ha⟩ ({⟨b,hb⟩} : Finset V))
    have he : (s : Set V) = ({⟨a,ha⟩,⟨b,hb⟩} : Set V) := by ext; simp [s]
    unfold C
    rw [← he]
    exact (finrank_span_finset_le_card _).trans hs
  have hnot : ¬K ≤ C := by
    intro h
    have hh := Submodule.finrank_mono h
    change 3 ≤ Module.finrank (ZMod 2) K at hdim
    omega
  obtain ⟨c,hcK,hcC⟩ : ∃ c : V, c ∈ K ∧ c ∉ C := by
    by_contra! h
    exact hnot h
  have hcA : (⟨a,ha⟩ : V) ∈ C := Submodule.subset_span (by simp)
  have hcB : (⟨b,hb⟩ : V) ∈ C := Submodule.subset_span (by simp)
  have hc0 : c.val ≠ 0 := fun h => hcC ((Subtype.ext h : c = 0).symm ▸ C.zero_mem)
  have hca : c.val ≠ a := fun h => hcC ((Subtype.ext h : c = ⟨a,ha⟩).symm ▸ hcA)
  have hcb : c.val ≠ b := fun h => hcC ((Subtype.ext h : c = ⟨b,hb⟩).symm ▸ hcB)
  have hcab : c.val ≠ a+b := fun h =>
    hcC ((Subtype.ext h : c = (⟨a,ha⟩ : V) + ⟨b,hb⟩).symm ▸ C.add_mem hcA hcB)
  have hcZ : (frozenBinaryPairing a c.val, frozenBinaryPairing b c.val) = (0,0) := hcK
  exact ⟨c.val,c.property,hc0,hca,hcb,hcab,congrArg Prod.fst hcZ,congrArg Prod.snd hcZ⟩

theorem mem_binary_span_pair_iff {n : ℕ} (a b c : BinaryPauli n) :
    c ∈ Submodule.span (ZMod 2) ({a,b} : Set (BinaryPauli n)) ↔
      c = 0 ∨ c = a ∨ c = b ∨ c = a + b := by
  rw [Submodule.mem_span_pair]
  have hf : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  constructor
  · rintro ⟨s,t,h⟩
    rcases hf s with rfl | rfl <;> rcases hf t with rfl | rfl
    · exact Or.inl (by simpa using h.symm)
    · exact Or.inr (Or.inr (Or.inl (by simpa using h.symm)))
    · exact Or.inr (Or.inl (by simpa using h.symm))
    · exact Or.inr (Or.inr (Or.inr (by simpa using h.symm)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,0,by simp⟩
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
    · exact ⟨1,1,by simp⟩

private theorem omitted_rank_add_orthogonal_ge_span {n : ℕ} (S : Set (PauliLabel n)) :
    Module.finrank (ZMod 2) (omittedBinarySpan S) ≤
      (omittedCommutationMatrix S).rank +
        Module.finrank (ZMod 2) ((pauliBilinForm n).orthogonal (omittedBinarySpan S)) := by
  let v (p : omittedLabels S) := frozenBinaryEquiv n p.val
  let W := omittedBinarySpan S
  let L := (binaryEvaluation v).comp W.subtype
  let K := LinearMap.ker L
  let V := (pauliBilinForm n).orthogonal W
  have hle : K.map W.subtype ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    intro w hw
    have horth : W ≤ LinearMap.ker (binaryPairingLinear x.val) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      change frozenBinaryPairing x.val (v p) = 0
      rw [frozenBinaryPairing_symm]
      exact congrFun (show L x = 0 from hx) p
    rw [pauliBilinForm_apply,frozenBinaryPairing_symm]
    exact horth hw
  have hK := Submodule.finrank_mono hle
  rw [Submodule.finrank_map_subtype_eq] at hK
  have hdim := L.finrank_range_add_finrank_ker
  have hRank : (omittedCommutationMatrix S).rank = Module.finrank (ZMod 2) (LinearMap.range L) :=
    omitted_rank_eq_evaluation_rank S
  change Module.finrank (ZMod 2) W ≤ _ + Module.finrank (ZMod 2) V
  change Module.finrank (ZMod 2) (LinearMap.ker L) ≤ Module.finrank (ZMod 2) V at hK
  omega

/-- A four-qubit family of pairing rank at most two has a common
three-dimensional commuting subspace in its ambient commutant. -/
theorem exists_central_triple_of_rank_le_two (S : Set (PauliLabel 4))
    (hrank : (omittedCommutationMatrix S).rank ≤ 2) :
    ∃ a b c : BinaryPauli 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ c ≠ 0 ∧
      c ≠ a ∧ c ≠ b ∧ c ≠ a + b ∧ frozenBinaryPairing a b = 0 ∧
      frozenBinaryPairing a c = 0 ∧ frozenBinaryPairing b c = 0 ∧
      ∀ q ∉ S, frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) b = 0 ∧
        frozenBinaryPairing (frozenBinaryEquiv 4 q) c = 0 := by
  classical
  let W := omittedBinarySpan S
  let V := (pauliBilinForm 4).orthogonal W
  let d := Module.finrank (ZMod 2) W
  have hv : Module.finrank (ZMod 2) V = 8 - d := by
    unfold V d
    rw [LinearMap.BilinForm.finrank_orthogonal (pauliBilinForm_nondegenerate 4), binary_finrank]
  have hqW (q : PauliLabel 4) (hq : q ∉ S) : frozenBinaryEquiv 4 q ∈ W :=
    Submodule.subset_span ⟨⟨q,mem_omittedLabels.mpr hq⟩,rfl⟩
  have horth (a : BinaryPauli 4) (ha : a ∈ V) (q : PauliLabel 4) (hq : q ∉ S) :
      frozenBinaryPairing (frozenBinaryEquiv 4 q) a = 0 := ha _ (hqW q hq)
  by_cases hsmall : d ≤ 3
  · have h5 : 5 ≤ Module.finrank (ZMod 2) V := by omega
    obtain ⟨a,ha,b,hb,ha0,hb0,hab,hab0⟩ := central_pair_in_dimension_three V (by omega)
    obtain ⟨c,hc,hc0,hca,hcb,hcab,hac,hbc⟩ := exists_third_of_dim_five V h5 a b ha hb
    exact ⟨a,b,c,ha0,hb0,hab,hc0,hca,hcb,hcab,hab0,hac,hbc,
      fun q hq => ⟨horth a ha q hq,horth b hb q hq,horth c hc q hq⟩⟩
  have hgap : (omittedCommutationMatrix S).rank + 2 ≤ d := by omega
  obtain ⟨a,b,haW,hbW,ha,hb,hab,hpair,hcomm⟩ := exists_radical_pair_of_rank_gap S hgap
  have haV : a ∈ V := by
    intro x hx
    change frozenBinaryPairing x a = 0
    rw [frozenBinaryPairing_symm]
    have hle : W ≤ LinearMap.ker (binaryPairingLinear a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,rfl⟩
      change frozenBinaryPairing a (frozenBinaryEquiv 4 q.val) = 0
      rw [frozenBinaryPairing_symm]
      exact (hcomm _ (mem_omittedLabels.mp q.property)).1
    exact hle hx
  have hbV : b ∈ V := by
    intro x hx
    change frozenBinaryPairing x b = 0
    rw [frozenBinaryPairing_symm]
    have hle : W ≤ LinearMap.ker (binaryPairingLinear b) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,rfl⟩
      change frozenBinaryPairing b (frozenBinaryEquiv 4 q.val) = 0
      rw [frozenBinaryPairing_symm]
      exact (hcomm _ (mem_omittedLabels.mp q.property)).2
    exact hle hx
  have hdim : 3 ≤ Module.finrank (ZMod 2) V := by
    by_contra! h
    have hbound := omitted_rank_add_orthogonal_ge_span S
    change d ≤ (omittedCommutationMatrix S).rank + Module.finrank (ZMod 2) V at hbound
    omega
  let C := Submodule.span (ZMod 2) ({a,b} : Set (BinaryPauli 4))
  have hC : Module.finrank (ZMod 2) C ≤ 2 := by
    let s : Finset (BinaryPauli 4) := {a,b}
    have h := finrank_span_finset_le_card (R := ZMod 2) s
    have he : (s : Set (BinaryPauli 4)) = ({a,b} : Set (BinaryPauli 4)) := by ext; simp [s]
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (s : Set (BinaryPauli 4))) ≤ s.card at h
    rw [he, show s.card = 2 by simp [s,hab]] at h
    exact h
  have hnot : ¬V ≤ C := by
    intro h
    have he := Submodule.finrank_mono h
    omega
  obtain ⟨c,hcV,hcC⟩ : ∃ c ∈ V, c ∉ C := by
    by_contra! hh
    exact hnot hh
  have hne : ¬(c = 0 ∨ c = a ∨ c = b ∨ c = a+b) := fun h => hcC ((mem_binary_span_pair_iff a b c).mpr h)
  exact ⟨a,b,c,ha,hb,hab,(fun e => hne (Or.inl e)),(fun e => hne (Or.inr (Or.inl e))),
    (fun e => hne (Or.inr (Or.inr (Or.inl e)))),(fun e => hne (Or.inr (Or.inr (Or.inr e)))),
    hpair,hcV a haW,hcV b hbW, fun q hq => ⟨horth a haV q hq,horth b hbV q hq,horth c hcV q hq⟩⟩

end PauliTomography

#print axioms PauliTomography.exists_third_of_dim_five
#print axioms PauliTomography.exists_central_triple_of_rank_le_two
