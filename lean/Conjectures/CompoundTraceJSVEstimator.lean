import Conjectures.CompoundTraceJSVActivity
import Conjectures.CompoundTraceJSVSchedule

/-! Rational parameters for each stage of the permanent estimate.
The observed ratios use only the matching returned by a walk. -/

namespace CompoundTrace.RandomTape.JSV
open Finset

structure Estimate (n : ℕ) where
  P : ℚ
  H : Fin n → Fin n → ℚ

def accuracy (n T : ℕ) := 1024*(n+1)^2*(T+1)

variable {n N : ℕ}

def fullNat (M : Input n) (σ : Matching n) : ℕ := ∏ j, M (σ j) j

theorem cast_fullNat (M : Input n) (σ : Matching n) :
    (fullNat M σ : ℝ) = full M σ := by simp [fullNat,full,edge]

noncomputable def Estimate.holes (x : Estimate n) : Holes n := fun i v => (x.H i v : ℝ)

def Estimate.Valid (x : Estimate n) (M : Input n) (T t : ℕ) : Prop :=
  Balanced M x.holes ∧ |(x.P:ℝ) - total M| ≤ (t:ℝ)/(8*T)*total M

def Estimate.update (x : Estimate n) (a d : ℚ) (b : Fin n → Fin n → ℚ) : Estimate n :=
  ⟨x.P*(2*d/a),fun i v => x.H i v*a/b i v⟩

abbrev Test (n : ℕ) := Option (Option (Fin n × Fin n))

def observe (M M' : Input n) (i : Test n) (s : State n) : ℚ :=
  match i with
  | none => if s.1 = none then 1 else 0
  | some none => if s.1 = none then (fullNat M' s.2:ℚ)/(2*fullNat M s.2) else 0
  | some (some (x,v)) => if s.1 = some x ∧ s.2 x = v then 1 else 0

def empirical (M M' : Input n) (v : Fin N → State n) (i : Test n) : ℚ :=
  (∑ j, observe M M' i (v j))/N

def Estimate.advance (x : Estimate n) (M M' : Input n) (v : Fin N → State n) : Estimate n :=
  x.update (empirical M M' v none) (empirical M M' v (some none))
    (fun i w => empirical M M' v (some (some (i,w))))

end CompoundTrace.RandomTape.JSV
