module

public import Conjectures.MajorityTournament.Profile

/-!
# Bookkeeping for the first 84 positions

Arc weights are credited only to the winner. Their total is fixed by
symmetry. Each tie discount is covered at a preceding position.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Finset

def Tied (G : ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∃ a < x, x - a = 2 * interval G x a x

noncomputable section
open scoped Classical

def isTie (G : ℕ → ℕ → Prop) (x : ℕ) : Bool := decide (Tied G x)

def prize (W : ℕ → ℕ → ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) :=
  ∑ y ∈ range 84, if G x y then W x y else 0

end

def credits (T : ℕ → ℕ → ℕ → ℕ) (x d : ℕ) :=
  T (x+1) 1 (min d 43) + T (x+2) 2 (min d 43)

def debits (T : ℕ → ℕ → ℕ → ℕ) (x d : ℕ) (t : Bool) :=
  if t then T x 1 (min d 43) + T x 2 (min d 43) else 0

def offsetCharge (T : ℕ → ℕ → ℕ → ℕ) (x d : ℕ) (t : Bool) :=
  1000000 + credits T x d - debits T x d t

structure WeightsOK (W : ℕ → ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ) : Prop where
  symm : ∀ x < 84, ∀ y < 84, W x y = W y x
  within : ∀ x < 84, ∀ y < 84, x/3 = y/3 → W x y = 0
  small : ∀ x < 84, ∀ y < 84, W x y < 200000
  previous : ∀ x < 84, ∀ k ∈ ({1,2} : Finset ℕ), ∀ d ≤ 43, x < k → T x k d = 0
  mono : ∀ x < 84, ∀ k ∈ ({1,2} : Finset ℕ), ∀ d ≤ 43, ∀ e ≤ d, T x k d ≤ T x k e
  limit : ∀ x < 86, ∀ k ∈ ({1,2} : Finset ℕ), ∀ d ≤ 43, T x k d < 300000

end MajorityTournament.Charge
