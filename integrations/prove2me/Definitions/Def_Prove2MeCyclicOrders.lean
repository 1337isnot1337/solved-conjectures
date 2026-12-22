import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeCyclicOrders

def represents {n : ℕ} (A : Finset (ZMod n)) (k : ℕ) (x : ZMod n) : Prop :=
  ∃ f : Fin k → ZMod n, (∀ i, f i ∈ A) ∧ ∑ i, f i = x

def orders {n : ℕ} (A : Finset (ZMod n)) (t h : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ ∀ x, represents A k x} t ∧
  IsLeast {k : ℕ | ∀ x, ∃ j ≤ k, represents A j x} h

end Prove2MeCyclicOrders
