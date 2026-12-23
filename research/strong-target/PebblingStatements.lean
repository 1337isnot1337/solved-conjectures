import PebblingSemantics
import PebblingFamilies

/-! Statement checks for the PR. Spell out the hypothesis, demand size,
support, actual moves, and threshold formulas independently of the proof. -/

open Finset SimpleGraph StrongTarget
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {C D : V → ℕ}
variable (hc : ∀ u v w, v ≠ u → ¬ G.Adj u v → w ≠ u → ¬ G.Adj u w →
  ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z)

include hc in
example (ht : 0 < ∑ v, D v) :
    target G D + #{v | 0 < D v} ≤ single G (∑ v, D v) + 1 :=
  strong_target hc ht

include hc in
example (ht : 0 < ∑ v, D v)
    (large : single G (∑ v, D v) + 1 ≤ (∑ v, C v) + #{v | 0 < D v}) :
    ∃ A, Relation.ReflTransGen (fun X Y : V → ℕ =>
      ∃ i j, G.Adj i j ∧ 2 ≤ X i ∧ Y i = X i - 2 ∧ Y j = X j + 1 ∧
        ∀ k, k ≠ i → k ≠ j → Y k = X k) C A ∧ ∀ v, D v ≤ A v :=
  strong_moves hc ht large

include hc in
example (m : ℕ) : target G D ≤ m ↔
    ∀ X : V → ℕ, m ≤ ∑ v, X v → ∃ A, Relation.ReflTransGen (Move G) X A ∧ D ≤ A :=
  target_iff hc D m

include hc in
example (t m : ℕ) : single G t ≤ m ↔
    ∀ r (X : V → ℕ), m ≤ ∑ v, X v →
      ∃ A, Relation.ReflTransGen (Move G) X A ∧ ∀ v, (if v = r then t else 0) ≤ A v :=
  single_iff hc t m

include hc in
example (hne : G ≠ ⊤) (t : ℕ) (ht : 1 ≤ t) :
    single G t = max (Fintype.card V + 2 * t - 2)
      (4 * t + (Fintype.card V - connectivity G) - 2) :=
  single_exact hc hne ht

example (hne : G ≠ ⊤) :
    connectivity G = sInf {k | ∃ P Q : Finset V, (P.Nonempty ∧ Q.Nonempty ∧
      ∀ x ∈ P, ∀ y ∈ Q, x ≠ y ∧ ¬ G.Adj x y) ∧ #(P ∪ Q) + k = Fintype.card V} := by
  rw [connectivity, ite_eq_right hne]
  rfl

example (hn : 2 ≤ Fintype.card V) (t : ℕ) (ht : 1 ≤ t) :
    single (⊤ : SimpleGraph V) t = Fintype.card V + 2 * t - 2 :=
  complete_exact hn ht

example (hn : Fintype.card V = 1) :
    target G D = (∑ v, D v) ∧ single G (∑ v, D v) = ∑ v, D v :=
  singleton_exact hn G D

example {n : ℕ} (hn : 6 ≤ n) (d : Fin n → ℕ) (ht : 0 < mass d) :
    target (cycleGraph n)ᶜ d + supp d ≤ single (cycleGraph n)ᶜ (mass d) + 1 :=
  strong_target (cycle_complement hn) ht
