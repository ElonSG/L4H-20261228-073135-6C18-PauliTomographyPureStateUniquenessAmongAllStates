import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Pi

open scoped ComplexOrder

abbrev QubitIndex (n : ℕ) := Fin n → Fin 2
abbrev PauliLabel (n : ℕ) := Fin n → Fin 4
abbrev RegisterMatrix (n : ℕ) := Matrix (QubitIndex n) (QubitIndex n) ℂ

noncomputable def singlePauli (k : Fin 4) (i j : Fin 2) : ℂ :=
  if k = 0 then (if i = j then 1 else 0)
  else if k = 1 then (if i = j then 0 else 1)
  else if k = 2 then (if i = j then 0 else if i = 0 then -Complex.I else Complex.I)
  else (if i ≠ j then 0 else if i = 0 then 1 else -1)

noncomputable def pauliObservable {n : ℕ} (p : PauliLabel n) : RegisterMatrix n :=
  Matrix.of fun i j => ∏ a : Fin n, singlePauli (p a) (i a) (j a)

def registerState {n : ℕ} (ρ : RegisterMatrix n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def registerPure {n : ℕ} (ρ : RegisterMatrix n) : Prop :=
  registerState ρ ∧ ρ.rank = 1

def equalPauliData {n : ℕ} (S : Set (PauliLabel n)) (ρ σ : RegisterMatrix n) : Prop :=
  ∀ p ∈ S, (pauliObservable p * ρ).trace = (pauliObservable p * σ).trace

def pauliUDP {n : ℕ} (S : Set (PauliLabel n)) : Prop :=
  ∀ ρ σ : RegisterMatrix n, registerPure ρ → registerPure σ → equalPauliData S ρ σ → ρ = σ

def pauliUDA {n : ℕ} (S : Set (PauliLabel n)) : Prop :=
  ∀ ρ σ : RegisterMatrix n, registerPure ρ → registerState σ → equalPauliData S ρ σ → ρ = σ

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ S : Set (PauliLabel n), (fun _ => 0) ∈ S → pauliUDP S → pauliUDA S
