import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Shared definitions for proper conflict-free list coloring. A singleton
is counted at its unique vertex. The value `none` represents a hole. -/

namespace PCF

open Finset

variable {V C : Type}

structure Simple (N : V → Finset V) : Prop where
  symm : ∀ {x y}, y ∈ N x → x ∈ N y
  loopless : ∀ x, x ∉ N x

structure Proper (N : V → Finset V) (A : V → Finset C) (f : V → Option C) : Prop where
  listed : ∀ x c, f x = some c → c ∈ A x
  diff : ∀ x y c, y ∈ N x → f x = some c → f y ≠ some c

variable [DecidableEq V] [DecidableEq C]

def singles (f : V → Option C) (S : Finset V) :=
  S.filter fun x => f x ≠ none ∧ ∀ y ∈ S, f y = f x → y = x

def holes (f : V → Option C) (S : Finset V) :=
  S.filter fun x => f x = none

def nonsingles (f : V → Option C) (S : Finset V) :=
  S \ (holes f S ∪ singles f S)

def incidence (T : Finset (Finset V)) (x : V) := T.filter fun S => x ∈ S

structure Data (N : V → Finset V) (A : V → Finset C) (T B : Finset (Finset V))
    (Q L M : ℕ) (K ξ : ℝ) : Prop where
  simple : Simple N
  degree : ∀ x, (N x).card ≤ Q
  lists : ∀ x, (A x).card = Q
  tests : ∀ S ∈ T, K * Real.log Q ≤ (S.card:ℝ) ∧ S.card ≤ Q
  test_inc : ∀ x, (incidence T x).card ≤ Q
  small : ∀ S ∈ B, S.card ≤ L
  small_inc : ∀ x, (incidence B x).card ≤ M
  size : L ≤ Q
  count : M ≤ Q
  budget : (M:ℝ) * (L:ℝ)^3 ≤ ξ * (Q:ℝ)^2

structure Good (N : V → Finset V) (A : V → Finset C) (T B : Finset (Finset V))
    (γ : ℝ) (f : V → Option C) : Prop where
  proper : Proper N A f
  small : ∀ S ∈ B, (nonsingles f S).card ≤ 2
  tests : ∀ S ∈ T, ((holes f S).card:ℝ) + γ * S.card ≤ (singles f S).card

/-- The partial list coloring lemma, uniformly in the graph, lists and families. -/
def Partial (γ ξ K : ℝ) (Q₀ : ℕ) : Prop :=
  ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (N : V → Finset V) (A : V → Finset C) (T B : Finset (Finset V)) (Q L M : ℕ),
    Q₀ ≤ Q → Data N A T B Q L M K ξ → ∃ f, Good N A T B γ f

end PCF
