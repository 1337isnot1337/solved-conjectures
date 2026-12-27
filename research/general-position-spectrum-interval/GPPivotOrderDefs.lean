import GPTopDefs

/-! # Comparisons in the order defined by a sequence of pivots -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {N J T : Finset V} {p L k : V → ℕ}
  {i u w x y : V} {m : ℕ}

def Past (N : Finset V) (p : V → ℕ) (m : ℕ) (x : V) : Prop := x ∈ N ∧ p x < m
def Seen (U : Arcs V) (N : Finset V) (p : V → ℕ) (m : ℕ) (x : V) : Prop :=
  ∃ z, Past N p m z ∧ U z x
def Agree (U : Arcs V) (N : Finset V) (p : V → ℕ) (m : ℕ) (x y : V) : Prop :=
  ∀ z, Past N p m z → (U z x ↔ U z y)

structure PivotOrder (U : Arcs V) (N : Finset V) (p L k : V → ℕ) : Prop where
  inj : Set.InjOn p ↑N
  front : ∀ u ∈ N, ∀ x, ¬ Past N p (p u) x → u ≠ x →
    Agree U N p (p u) u x → ¬ Seen U N p (p u) u → k u < k x
  back : ∀ u ∈ N, ∀ x, ¬ Past N p (p u) x → u ≠ x →
    Agree U N p (p u) u x → Seen U N p (p u) u → k x < k u
  neg : ∀ u ∈ N, ∀ x y, ¬ Past N p (p u) x → ¬ Past N p (p u) y →
    u ≠ x → u ≠ y → Agree U N p (p u) x y → ¬ Seen U N p (p u) x →
    U u x → ¬ U u y → k x < k y
  pos : ∀ u ∈ N, ∀ x y, ¬ Past N p (p u) x → ¬ Past N p (p u) y →
    u ≠ x → u ≠ y → Agree U N p (p u) x y → Seen U N p (p u) x →
    U u x → ¬ U u y → k y < k x
  tie : ∀ x y, x ∉ N → y ∉ N → (∀ z ∈ N, U z x ↔ U z y) → L y < L x → k x < k y

end GPInterval.Rank.Pair.Top
