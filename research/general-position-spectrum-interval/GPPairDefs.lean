import GPCutVertex

/-!
# A path cut with two distinguished vertices

The path A ends at p. The opposite side W is kept fixed while all
edges into B together with q are directed inward. The vertices other
than p in A, and all vertices in B, are anticomplete to W.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*}

def Clique (U : Arcs V) (W : Finset V) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → U a b

/-- Transitive orientation with q a sink on the selected set when present. -/
def Anchored (U : Arcs V) (q : V) (M : Finset V) : Prop :=
  ∃ D, Orients U D ∧ TransitiveOn D M ∧ (q ∈ M → ∀ x ∈ M, ¬ D q x)

noncomputable def anchoredCap (U : Arcs V) (q : V) (R : Finset V) : ℕ := by
  classical
  exact (R.powerset.filter (Anchored U q)).sup Finset.card

theorem anchored_le {U : Arcs V} {q : V} {M R : Finset V} (sub : M ⊆ R) (ok : Anchored U q M) :
    M.card ≤ anchoredCap U q R := by
  classical
  unfold anchoredCap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, ok⟩)

def sideWithSource (U F : Arcs V) (W : Finset V) (p : V) : Arcs V :=
  fun x y => restricted F W x y ∨ x = p ∧ y ∈ W ∧ U p y

def AvoidBound (U F : Arcs V) (W : Finset V) (p : V) : Prop :=
  ∀ S ⊆ W, General (restricted F W) S →
    (∀ x ∈ S, ∀ n, ¬ Walk (sideWithSource U F W p) n p x) →
    S.card + 3 ≤ scoreOn F W

variable [DecidableEq V]

structure Cut (U : Arcs V) (A B W : Finset V) (p q : V) (r : V → ℕ) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  path : PathOrder U A r
  hp : p ∈ A
  last : r p + 1 = A.card
  ab : Disjoint A B
  aw : Disjoint A W
  bw : Disjoint B W
  qa : q ∉ A
  qb : q ∉ B
  qw : q ∉ W
  cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ W ∨ x = q
  sep : ∀ x ∈ B, ∀ y ∈ W, ¬ U x y
  gate : ∀ x ∈ A, ∀ y ∈ W, U x y → x = p

/-- Making one vertex in the union of B and {q} a sink preserves
the path and the fixed orientation on W. -/
structure State (U F : Arcs V) (A B W : Finset V) (p q : V) (r : V → ℕ)
    (D : Arcs V) : Prop where
  o : Orients U D
  rank : Ranked D A r A.card
  fixed : ∀ x ∈ W, ∀ y ∈ W, D x y ↔ F x y
  out : ∀ x ∈ A, ∀ y, y ∉ A → U x y → D x y
  sink : ∀ x ∈ W, U x q → D x q

end GPInterval.Rank.Pair
