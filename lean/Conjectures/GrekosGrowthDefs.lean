import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite sums and the conditions on ordinary terms in the construction
of a basis with prescribed orders after deletions. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

def Rep (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ j, x j ∈ A) ∧ ∑ j, x j = n

def Full (P : Set ℕ) (v m : ℕ) : Prop :=
  ∀ n : ℕ, ∃ x : Fin v → ℕ, (∀ j, x j ∈ P) ∧ (∑ j, x j) ≡ n [MOD m]

def Separated (P : Set ℕ) (h m b : ℕ) : Prop :=
  ∀ x y : Fin (h-2) → ℕ, (∀ j, x j ∈ P) → (∀ j, y j ∈ P) →
    ¬ (∑ j, x j) ≡ b + (∑ j, y j) [MOD m]

structure Ordinary (P : Set ℕ) (h m : ℕ) : Prop where
  pos : 0 < m
  zero : 0 ∈ P
  periodic : ∀ x y : ℕ, x ≡ y [MOD m] → (x ∈ P ↔ y ∈ P)
  full : Full P (h-1) m

structure NewBlock (P Q : Set ℕ) (h m R X M b : ℕ) : Prop where
  ordinary : Ordinary Q h M
  multiple : m ∣ M
  high : R < X
  mark : X ≤ b
  good : b ∈ P
  strict : b ∉ Q
  sub : Q ⊆ P
  before : ∀ n < X, n ∈ P → n ∈ Q
  cover : ∀ n ≥ X, Rep {x | R < x ∧ x ∈ Q} h n
  sep : Separated {x | x ≤ R ∨ x ∈ Q} h M b

end
end GrekosOrderGrowth
