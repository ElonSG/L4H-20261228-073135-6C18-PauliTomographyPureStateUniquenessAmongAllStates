import CentralCliffordAlignment
import FourQubitCommutationRank

open Matrix Finset

namespace PauliTomography

private theorem local_binary_commutation (p q : Fin 4) :
    (if p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q then (1 : ZMod 2) else 0) =
      (letterBinary p).1 * (letterBinary q).2 + (letterBinary p).2 * (letterBinary q).1 := by
  have h : ∀ p q : Fin 4,
      (if p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q then (1 : ZMod 2) else 0) =
        (letterBinary p).1 * (letterBinary q).2 + (letterBinary p).2 * (letterBinary q).1 := by decide
  exact h p q

theorem commutationPairing_eq_binary {n : ℕ} (p q : PauliLabel n) :
    commutationPairing p q = frozenBinaryPairing (frozenBinaryEquiv n p) (frozenBinaryEquiv n q) := by
  unfold commutationPairing frozenBinaryPairing
  apply Finset.sum_congr rfl
  intro i _
  exact local_binary_commutation (p i) (q i)

private theorem active_letterBinary_pair (x y : ZMod 2) : letterBinary (binaryPauli x y) = (x,y) := by
  have h : ∀ x y : ZMod 2, letterBinary (binaryPauli x y) = (x,y) := by decide
  exact h x y

private theorem central_letterBinary (x : ZMod 2) :
    letterBinary (if x = 0 then 0 else 3) = (0,x) := by
  have h : ∀ x : ZMod 2, letterBinary (if x = 0 then 0 else 3) = (0,x) := by decide
  exact h x

theorem physicalFibreLabel_pairing (a b : FibreLabel) :
    commutationPairing (physicalFibreLabel a) (physicalFibreLabel b) = activePairing a.1 b.1 := by
  rw [commutationPairing_eq_binary]
  unfold frozenBinaryPairing
  change (∑ i : Fin (2 + 2),
    ((letterBinary (physicalFibreLabel a i)).1 * (letterBinary (physicalFibreLabel b i)).2 +
    (letterBinary (physicalFibreLabel a i)).2 * (letterBinary (physicalFibreLabel b i)).1)) = _
  rw [Fin.sum_univ_add]
  simp only [physicalFibreLabel, activeCentralLabel, Fin.append_left, Fin.append_right,
    central_letterBinary, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, activePauliLabel,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, active_letterBinary_pair,
    activePairing]
  ring

/-- A pairing-preserving permutation transfers the no-three-pairs
hypothesis to the physical fibre model on the retained image. -/
theorem no_three_physical_fibre_pairs_of_original {S : Set (PauliLabel 4)}
    (e : PauliLabel 4 ≃ PauliLabel 4)
    (he : ∀ p q, commutationPairing (e p) (e q) = commutationPairing p q)
    (hNo : ¬∃ f : Fin 3 × Bool ↪ PauliLabel 4, (∀ u, f u ∉ S) ∧
      ∀ i, commutationPairing (f (i,false)) (f (i,true)) ≠ 0) :
    ¬ThreeFibrePairs (physicalOmittedFibres (e '' S)) := by
  rintro ⟨g,hg,hpair⟩
  let f : (Fin 3 × Bool) ↪ PauliLabel 4 :=
    g.trans (Function.Embedding.trans ⟨physicalFibreLabel, physicalFibreLabel_injective⟩ e.symm.toEmbedding)
  apply hNo
  refine ⟨f, ?_, ?_⟩
  · intro u hu
    apply hg u
    exact ⟨f u,hu,e.apply_symm_apply _⟩
  · intro i
    rw [← he, show e (f (i,false)) = physicalFibreLabel (g (i,false)) from e.apply_symm_apply _,
      show e (f (i,true)) = physicalFibreLabel (g (i,true)) from e.apply_symm_apply _,
      physicalFibreLabel_pairing]
    exact hpair i

private def activeEvaluation {ι : Type*} (f : ι → ActiveFour) :
    ActiveFour →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x i := activePairing (f i) x
  map_add' x y := funext fun i => activePairing_add_right (f i) x y
  map_smul' s x := funext fun i => activePairing_smul_right s (f i) x

/-- The pairing matrix of an active family has rank at most the
dimension of the span of its active projections. -/
theorem active_span_top_of_pairing_rank_four {ι : Type*} [Fintype ι]
    (f : ι → ActiveFour)
    (hrank : 4 ≤ (Matrix.of fun i j => activePairing (f i) (f j)).rank) :
    Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
  let W := Submodule.span (ZMod 2) (Set.range f)
  let E := activeEvaluation f
  let M : Matrix ι ι (ZMod 2) := Matrix.of fun i j => activePairing (f i) (f j)
  have hc (j : ι) : M.col j = E (f j) := rfl
  have hspan : Submodule.span (ZMod 2) (Set.range M.col) = W.map E := by
    unfold W
    rw [Submodule.map_span]
    congr 1
    rw [← Set.range_comp, show M.col = E ∘ f from funext hc]
  have hbound : M.rank ≤ Module.finrank (ZMod 2) W := by
    rw [Matrix.rank_eq_finrank_span_cols, hspan]
    exact Submodule.finrank_map_le _ _
  have hcard : Module.finrank (ZMod 2) ActiveFour = 4 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  exact Submodule.eq_top_of_finrank_eq (by
    change Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) ActiveFour
    have hle := W.finrank_le
    change 4 ≤ M.rank at hrank
    omega)

/-- A pairing-preserving signed relabeling with commutation rank four has
spanning active projections as soon as all omissions lie in the chart. -/
theorem physical_active_span_of_original_rank_four {S : Set (PauliLabel 4)}
    (e : PauliLabel 4 ≃ PauliLabel 4)
    (he : ∀ p q, commutationPairing (e p) (e q) = commutationPairing p q)
    (hform : ∀ q ∉ e '' S, ∃ c, physicalFibreLabel c = q)
    (hrank : 4 ≤ (omittedCommutationMatrix S).rank) :
    Submodule.span (ZMod 2) (activeProjections (physicalOmittedFibres (e '' S))) = ⊤ := by
  classical
  have hc (p : omittedLabels S) : ∃ c, physicalFibreLabel c = e p.val := by
    apply hform
    intro h
    obtain ⟨q,hq,heq⟩ := h
    exact (mem_omittedLabels.mp p.property) ((e.injective heq) ▸ hq)
  choose f hf using hc
  have hM : (Matrix.of fun i j => activePairing (f i).1 (f j).1) = omittedCommutationMatrix S := by
    ext i j
    change activePairing (f i).1 (f j).1 = commutationPairing i.val j.val
    rw [← physicalFibreLabel_pairing, hf, hf, he]
  have htop := active_span_top_of_pairing_rank_four (fun p => (f p).1) (hM ▸ hrank)
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨f i, ?_, rfl⟩
  change physicalFibreLabel (f i) ∉ e '' S
  rw [hf]
  rintro ⟨p,hp,heq⟩
  exact (mem_omittedLabels.mp i.property) ((e.injective heq) ▸ hp)

end PauliTomography

#print axioms PauliTomography.commutationPairing_eq_binary
#print axioms PauliTomography.physicalFibreLabel_pairing
#print axioms PauliTomography.no_three_physical_fibre_pairs_of_original
#print axioms PauliTomography.physical_active_span_of_original_rank_four
