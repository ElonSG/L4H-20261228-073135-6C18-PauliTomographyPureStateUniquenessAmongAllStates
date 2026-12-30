import FrozenSymplecticLabels
import Mathlib.LinearAlgebra.StdBasis

open Finset

namespace PauliTomography

theorem frozenBinaryPairing_symm {n : ℕ} (a b : BinaryPauli n) :
    frozenBinaryPairing a b = frozenBinaryPairing b a := by
  unfold frozenBinaryPairing
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem frozenBinaryPairing_add_left {n : ℕ} (a b c : BinaryPauli n) :
    frozenBinaryPairing (a + b) c = frozenBinaryPairing a c + frozenBinaryPairing b c := by
  rw [frozenBinaryPairing_symm (a + b), frozenBinaryPairing_add_right,
    frozenBinaryPairing_symm c a, frozenBinaryPairing_symm c b]

theorem frozenBinaryPairing_smul_left {n : ℕ} (s : ZMod 2) (a b : BinaryPauli n) :
    frozenBinaryPairing (s • a) b = s * frozenBinaryPairing a b := by
  rw [frozenBinaryPairing_symm (s • a), frozenBinaryPairing_smul_right,
    frozenBinaryPairing_symm b a]

def binaryPairingLinear {n : ℕ} (a : BinaryPauli n) : BinaryPauli n →ₗ[ZMod 2] ZMod 2 where
  toFun b := frozenBinaryPairing a b
  map_add' := frozenBinaryPairing_add_right a
  map_smul' s b := frozenBinaryPairing_smul_right s a b

theorem frozenBinaryPairing_zero_left {n : ℕ} (a : BinaryPauli n) :
    frozenBinaryPairing 0 a = 0 := by
  simp [frozenBinaryPairing]

theorem frozenBinaryPairing_zero_right {n : ℕ} (a : BinaryPauli n) :
    frozenBinaryPairing a 0 = 0 := by rw [frozenBinaryPairing_symm, frozenBinaryPairing_zero_left]

private theorem binary_add_self {n : ℕ} (a : BinaryPauli n) : a + a = 0 := by
  have h : ∀ a : ZMod 2 × ZMod 2, a + a = 0 := by decide
  funext i
  exact h (a i)

private theorem binary_sum_nonzero {n : ℕ} {a b : BinaryPauli n} (h : a ≠ b) :
    a + b ≠ 0 := by
  intro hzero
  apply h
  calc
    a = a + (b + b) := by rw [binary_add_self, add_zero]
    _ = b := by rw [← add_assoc, hzero, zero_add]

theorem frozenBinaryPairing_nondegenerate {n : ℕ} (a : BinaryPauli n) (ha : a ≠ 0) :
    ∃ b, frozenBinaryPairing a b = 1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hlocal : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 →
      ∃ y : ZMod 2 × ZMod 2, x.1 * y.2 + x.2 * y.1 = 1 := by decide
  obtain ⟨y,hy⟩ := hlocal (a i) hi
  refine ⟨Pi.single i y, ?_⟩
  unfold frozenBinaryPairing
  rw [Finset.sum_eq_single i]
  · rwa [Pi.single_eq_same]
  · intro j _ hh
    rw [Pi.single_eq_of_ne hh]
    simp
  · simp

theorem frozenBinaryPairing_common_partner {n : ℕ} (a b : BinaryPauli n)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c, frozenBinaryPairing a c = 1 ∧ frozenBinaryPairing b c = 1 := by
  obtain ⟨u,hu⟩ := frozenBinaryPairing_nondegenerate a ha
  obtain ⟨v,hv⟩ := frozenBinaryPairing_nondegenerate b hb
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases (frozenBinaryPairing b u) with hbu | hbu
  · rcases hcases (frozenBinaryPairing a v) with hav | hav
    · exact ⟨u + v, by rw [frozenBinaryPairing_add_right, hu, hav, add_zero],
        by rw [frozenBinaryPairing_add_right, hbu, hv, zero_add]⟩
    · exact ⟨v,hav,hv⟩
  · exact ⟨u,hu,hbu⟩

theorem binaryTransvection_preserves_pairing {n : ℕ} (d a b : BinaryPauli n) :
    frozenBinaryPairing (binaryTransvection d a) (binaryTransvection d b) =
      frozenBinaryPairing a b := by
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  unfold binaryTransvection
  simp only [frozenBinaryPairing_add_left, frozenBinaryPairing_add_right,
    frozenBinaryPairing_smul_left, frozenBinaryPairing_smul_right,
    frozenBinaryPairing_diag, mul_zero, add_zero]
  rw [frozenBinaryPairing_symm a d, mul_comm (frozenBinaryPairing d b), add_assoc, h, add_zero]

theorem binaryTransvection_linear {n : ℕ} (d : BinaryPauli n) :
    ∃ L : BinaryPauli n →ₗ[ZMod 2] BinaryPauli n, ∀ x, L x = binaryTransvection d x := by
  refine ⟨{ toFun := binaryTransvection d, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a b
    unfold binaryTransvection
    rw [frozenBinaryPairing_add_right, add_smul]
    abel
  · intro s a
    unfold binaryTransvection
    rw [frozenBinaryPairing_smul_right, smul_add, smul_smul]
    rfl

theorem binaryTransvection_maps {n : ℕ} {a b : BinaryPauli n} (h : frozenBinaryPairing a b = 1) :
    binaryTransvection (a + b) a = b := by
  unfold binaryTransvection
  rw [frozenBinaryPairing_add_left, frozenBinaryPairing_diag, frozenBinaryPairing_symm b a,
    h, zero_add, one_smul, ← add_assoc, binary_add_self, zero_add]

theorem binaryTransvection_fixes {n : ℕ} {d a : BinaryPauli n} (h : frozenBinaryPairing d a = 0) :
    binaryTransvection d a = a := by simp [binaryTransvection,h]

def binaryTransvectionChain {n : ℕ} : List (BinaryPauli n) → BinaryPauli n → BinaryPauli n
  | [] => id
  | d :: t => binaryTransvectionChain t ∘ binaryTransvection d

private theorem chain_maps_of_pairing_one {n : ℕ} (a b : BinaryPauli n)
    (h : frozenBinaryPairing a b = 1) :
    binaryTransvectionChain [a + b] a = b := binaryTransvection_maps h

/-- Any nonzero binary label can be sent to any other by at most two
transvections of the finite Pauli pairing. -/
theorem exists_binary_transvection_chain_map {n : ℕ} (a b : BinaryPauli n)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ t : List (BinaryPauli n), t.length ≤ 2 ∧ binaryTransvectionChain t a = b := by
  by_cases h : a = b
  · exact ⟨[], by simp, h⟩
  obtain ⟨c,hc,hd⟩ := frozenBinaryPairing_common_partner a b ha hb
  refine ⟨[a + c,c + b], by simp, ?_⟩
  change binaryTransvection (c + b) (binaryTransvection (a + c) a) = _
  rw [binaryTransvection_maps hc, binaryTransvection_maps (by rwa [frozenBinaryPairing_symm])]

theorem binaryTransvectionChain_preserves {n : ℕ} (t : List (BinaryPauli n))
    (a b : BinaryPauli n) :
    frozenBinaryPairing (binaryTransvectionChain t a) (binaryTransvectionChain t b) =
      frozenBinaryPairing a b := by
  induction t generalizing a b with
  | nil => rfl
  | cons d t ih =>
    simp only [binaryTransvectionChain, Function.comp_apply, ih, binaryTransvection_preserves_pairing]

theorem binaryTransvectionChain_linear {n : ℕ} (t : List (BinaryPauli n)) :
    ∃ L : BinaryPauli n →ₗ[ZMod 2] BinaryPauli n, ∀ x, L x = binaryTransvectionChain t x := by
  induction t with
  | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
  | cons d t ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨D,hD⟩ := binaryTransvection_linear d
    exact ⟨L.comp D, fun x => by simp [hL,hD,binaryTransvectionChain]⟩

theorem binaryTransvectionChain_append {n : ℕ} (a b : List (BinaryPauli n)) (x : BinaryPauli n) :
    binaryTransvectionChain (a ++ b) x = binaryTransvectionChain b (binaryTransvectionChain a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons d a ih => exact ih (binaryTransvection d x)

private theorem second_vector_fixing_first {n : ℕ}
    (a b c : BinaryPauli n) (hab : frozenBinaryPairing a b = 1) (hac : frozenBinaryPairing a c = 1) :
    ∃ t : List (BinaryPauli n), t.length ≤ 2 ∧
      (∀ d ∈ t, frozenBinaryPairing d a = 0) ∧ binaryTransvectionChain t b = c := by
  have hadd (b' c' : BinaryPauli n) (hb' : frozenBinaryPairing a b' = 1)
      (hc' : frozenBinaryPairing a c' = 1) : frozenBinaryPairing (b' + c') a = 0 := by
    rw [frozenBinaryPairing_symm, frozenBinaryPairing_add_right, hb', hc']
    decide
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases (frozenBinaryPairing b c) with hbc | hbc
  · let d := a + c
    have had : frozenBinaryPairing a d = 1 := by
      unfold d
      rw [frozenBinaryPairing_add_right, frozenBinaryPairing_diag, hac, zero_add]
    have hbd : frozenBinaryPairing b d = 1 := by
      unfold d
      rw [frozenBinaryPairing_add_right, frozenBinaryPairing_symm b a, hab, hbc, add_zero]
    have hdc : frozenBinaryPairing d c = 1 := by
      unfold d
      rw [frozenBinaryPairing_add_left, hac, frozenBinaryPairing_diag, add_zero]
    refine ⟨[b+d,d+c], by simp, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl
      · exact hadd b d hab had
      · exact hadd d c had hac
    · change binaryTransvection (d+c) (binaryTransvection (b+d) b) = c
      rw [binaryTransvection_maps hbd, binaryTransvection_maps hdc]
  · refine ⟨[b+c], by simp, ?_, chain_maps_of_pairing_one b c hbc⟩
    intro u hu
    have he : u = b+c := List.mem_singleton.mp hu
    rw [he]
    exact hadd b c hab hac

/-- An ordered binary symplectic pair can be aligned to any other
ordered symplectic pair by a chain of at most four transvections. -/
theorem exists_binary_transvection_chain_map_pair {n : ℕ}
    (a b A B : BinaryPauli n) (h : frozenBinaryPairing a b = 1)
    (hAB : frozenBinaryPairing A B = 1) :
    ∃ t : List (BinaryPauli n), t.length ≤ 4 ∧
      binaryTransvectionChain t a = A ∧ binaryTransvectionChain t b = B := by
  have ha : a ≠ 0 := by
    intro he
    rw [he, frozenBinaryPairing_zero_left] at h
    exact zero_ne_one h
  have hA : A ≠ 0 := by
    intro he
    rw [he, frozenBinaryPairing_zero_left] at hAB
    exact zero_ne_one hAB
  obtain ⟨t,hlen,ht⟩ := exists_binary_transvection_chain_map a A ha hA
  have hAb : frozenBinaryPairing A (binaryTransvectionChain t b) = 1 := by
    rw [← ht, binaryTransvectionChain_preserves, h]
  obtain ⟨u,hu,huorth,hm⟩ := second_vector_fixing_first A _ B hAb hAB
  have hfix (V : List (BinaryPauli n)) (hV : ∀ d ∈ V, frozenBinaryPairing d A = 0) :
      binaryTransvectionChain V A = A := by
    induction V with
    | nil => rfl
    | cons d V ih =>
      change binaryTransvectionChain V (binaryTransvection d A) = A
      rw [binaryTransvection_fixes (hV d (List.mem_cons_self ..))]
      exact ih (fun e he => hV e (List.mem_cons_of_mem _ he))
  refine ⟨t ++ u, by simp; omega, ?_, ?_⟩
  · rw [binaryTransvectionChain_append, ht, hfix u huorth]
  · rw [binaryTransvectionChain_append, hm]

private theorem partner_in_orthogonal_hyperplane {n : ℕ} (a b : BinaryPauli n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ c, frozenBinaryPairing a c = 0 ∧ frozenBinaryPairing b c = 1 := by
  obtain ⟨u,hu⟩ := frozenBinaryPairing_nondegenerate (a+b) (binary_sum_nonzero hab)
  rw [frozenBinaryPairing_add_left] at hu
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases (frozenBinaryPairing a u) with h | h
  · exact ⟨u,h,by rwa [h,zero_add] at hu⟩
  · obtain ⟨v,hav,hbv⟩ := frozenBinaryPairing_common_partner a b ha hb
    refine ⟨u + v, ?_, ?_⟩
    · rw [frozenBinaryPairing_add_right, h, hav]
      decide
    · have hb' : frozenBinaryPairing b u = 0 := by
        rw [h] at hu
        exact add_left_cancel (hu.trans (add_zero (1 : ZMod 2)).symm)
      rw [frozenBinaryPairing_add_right, hb', hbv, zero_add]

private theorem align_orthogonal_second {n : ℕ}
    (a b c : BinaryPauli n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c)
    (hbOrth : frozenBinaryPairing a b = 0) (hcOrth : frozenBinaryPairing a c = 0) :
    ∃ t : List (BinaryPauli n), t.length ≤ 2 ∧
      (∀ d ∈ t, frozenBinaryPairing d a = 0) ∧ binaryTransvectionChain t b = c := by
  have hadd (b' c' : BinaryPauli n) (hb' : frozenBinaryPairing a b' = 0)
      (hc' : frozenBinaryPairing a c' = 0) : frozenBinaryPairing (b' + c') a = 0 := by
    rw [frozenBinaryPairing_symm, frozenBinaryPairing_add_right, hb', hc', add_zero]
  obtain ⟨u,hau,hbu⟩ := partner_in_orthogonal_hyperplane a b ha hb hab
  obtain ⟨v,hav,hcv⟩ := partner_in_orthogonal_hyperplane a c ha hc hac
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨w,haw,hbw,hcw⟩ :
      ∃ w, frozenBinaryPairing a w = 0 ∧ frozenBinaryPairing b w = 1 ∧
        frozenBinaryPairing c w = 1 := by
    rcases hcases (frozenBinaryPairing c u) with hcu | hcu
    · rcases hcases (frozenBinaryPairing b v) with hbv | hbv
      · exact ⟨u+v, by rw [frozenBinaryPairing_add_right,hau,hav,add_zero],
          by rw [frozenBinaryPairing_add_right,hbu,hbv,add_zero],
          by rw [frozenBinaryPairing_add_right,hcu,hcv,zero_add]⟩
      · exact ⟨v,hav,hbv,hcv⟩
    · exact ⟨u,hau,hbu,hcu⟩
  refine ⟨[b+w,w+c], by simp, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact hadd b w hbOrth haw
    · exact hadd w c haw hcOrth
  · change binaryTransvection (w+c) (binaryTransvection (b+w) b) = c
    rw [binaryTransvection_maps hbw, binaryTransvection_maps (by rwa [frozenBinaryPairing_symm])]

theorem binaryTransvectionChain_injective {n : ℕ} (t : List (BinaryPauli n)) :
    Function.Injective (binaryTransvectionChain t) := by
  induction t with
  | nil => exact fun _ _ h => h
  | cons d t ih => exact ih.comp (binaryTransvection_involutive d).injective

/-- Independent commuting binary pairs can be aligned by at most four
transvections. Over the binary field two nonzero distinct vectors are
independent. -/
theorem exists_binary_transvection_chain_map_orthogonal_pair {n : ℕ}
    (a b A B : BinaryPauli n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ≠ B)
    (h : frozenBinaryPairing a b = 0) (h' : frozenBinaryPairing A B = 0) :
    ∃ t : List (BinaryPauli n), t.length ≤ 4 ∧
      binaryTransvectionChain t a = A ∧ binaryTransvectionChain t b = B := by
  obtain ⟨t,hlen,ht⟩ := exists_binary_transvection_chain_map a A ha hA
  have hAb : frozenBinaryPairing A (binaryTransvectionChain t b) = 0 := by
    rw [← ht,binaryTransvectionChain_preserves,h]
  have hinj := binaryTransvectionChain_injective t
  have hnonzero : binaryTransvectionChain t b ≠ 0 := by
    obtain ⟨L,hL⟩ := binaryTransvectionChain_linear t
    have hzero : binaryTransvectionChain t 0 = 0 := (hL 0).symm.trans L.map_zero
    exact fun hzero' => hb (hinj (hzero'.trans hzero.symm))
  have hd : A ≠ binaryTransvectionChain t b := fun he => hab (hinj (ht.trans he))
  obtain ⟨u,hu,huorth,hm⟩ := align_orthogonal_second A _ B hA hnonzero hB hd hAB hAb h'
  have hfix (V : List (BinaryPauli n)) (hV : ∀ d ∈ V, frozenBinaryPairing d A = 0) :
      binaryTransvectionChain V A = A := by
    induction V with
    | nil => rfl
    | cons d V ih =>
      change binaryTransvectionChain V (binaryTransvection d A) = A
      rw [binaryTransvection_fixes (hV d (List.mem_cons_self ..))]
      exact ih (fun e he => hV e (List.mem_cons_of_mem _ he))
  refine ⟨t ++ u, by simp; omega, ?_, ?_⟩
  · rw [binaryTransvectionChain_append, ht, hfix u huorth]
  · rw [binaryTransvectionChain_append, hm]

end PauliTomography

#print axioms PauliTomography.binaryTransvection_preserves_pairing
#print axioms PauliTomography.exists_binary_transvection_chain_map
#print axioms PauliTomography.exists_binary_transvection_chain_map_pair
#print axioms PauliTomography.exists_binary_transvection_chain_map_orthogonal_pair
