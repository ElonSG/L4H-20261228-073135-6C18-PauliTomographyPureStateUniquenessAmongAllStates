import RankEightPauliEntries

open Finset Matrix

namespace PauliTomography

private def singleEntryPhase (p : Fin 4) : ℂ := if p = 2 then -Complex.I else 1

private theorem singleEntryPhase_ne (p : Fin 4) : singleEntryPhase p ≠ 0 := by
  unfold singleEntryPhase
  split <;> simp

/-- The entry at the all-zero row and at the column determined by the
flip. Each Y factor contributes `-I`. -/
noncomputable def pauliEntryPhase {n : ℕ} (p : PauliLabel n) : ℂ :=
  ∏ i, singleEntryPhase (p i)

theorem pauliEntryPhase_ne {n : ℕ} (p : PauliLabel n) : pauliEntryPhase p ≠ 0 := by
  unfold pauliEntryPhase
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => singleEntryPhase_ne (p i))

private theorem singleEntryPhase_sq (p : Fin 4) :
    singleEntryPhase p ^ 2 =
      (bitSign ((letterBinary p).2 * (letterBinary p).1) : ℂ) := by
  fin_cases p <;> norm_num [singleEntryPhase, bitSign, letterBinary, Complex.I_sq]

theorem pauliEntryPhase_sq {n : ℕ} (p : PauliLabel n) :
    pauliEntryPhase p ^ 2 = (binaryWalsh (pauliPhase p) (pauliFlip p) : ℂ) := by
  rw [pauliEntryPhase, ← Finset.prod_pow, binaryWalsh, Complex.ofReal_prod]
  exact Finset.prod_congr rfl (fun i _ => singleEntryPhase_sq (p i))

private theorem single_entry_phase_of_flip (p : Fin 4) (x y : Fin 2)
    (h : ZMod.finEquiv 2 y = ZMod.finEquiv 2 x + (letterBinary p).1) :
    singlePauli p x y = singleEntryPhase p *
      (bitSign ((letterBinary p).2 * ZMod.finEquiv 2 x) : ℂ) := by
  fin_cases p <;> fin_cases x <;> fin_cases y <;>
    norm_num [singlePauli, singleEntryPhase, bitSign, letterBinary] at *
  all_goals
    exfalso
    revert h
    decide

/-- Pauli matrix entries are a fixed phase times a binary character on
the flip graph, and vanish off that graph. -/
theorem pauli_observable_computational_entry {n : ℕ} (p : PauliLabel n)
    (x y : QubitIndex n) :
    pauliObservable p x y =
      if binaryRegisterEquiv n y = binaryRegisterEquiv n x + pauliFlip p then
        pauliEntryPhase p * (binaryWalsh (pauliPhase p) (binaryRegisterEquiv n x) : ℂ)
      else 0 := by
  classical
  split
  · rename_i h
    change (∏ i, singlePauli (p i) (x i) (y i)) =
      pauliEntryPhase p * (binaryWalsh (pauliPhase p) (binaryRegisterEquiv n x) : ℂ)
    rw [pauliEntryPhase, binaryWalsh, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => single_entry_phase_of_flip _ _ _ (congrFun h i))
  · rename_i h
    exact not_not.mp (fun hn => h ((pauliObservable_entry_ne_zero_iff p x y).mp hn))

end PauliTomography

#print axioms PauliTomography.pauli_observable_computational_entry
