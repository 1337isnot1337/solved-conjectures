import GPDegreeDefs

/-!
# A clique with exactly two common neighbours outside it

The two attachment vertices p and q may be adjacent. The path variant
records a Hamilton order with the clique between them and a target at
most the transitive capacity of the outside.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U : Arcs V} {X : Finset V} {p q : V}

structure Ear (U : Arcs V) (X : Finset V) (p q : V) : Prop where
  adj : ∀ z ∈ X, ∀ v, U z v ↔ (v ∈ X ∧ v ≠ z) ∨ v = p ∨ v = q
  px : p ∉ X
  qx : q ∉ X
  pq : p ≠ q

theorem Ear.rev (ear : Ear U X p q) : Ear U X q p := by
  refine ⟨?_, ear.qx, ear.px, ear.pq.symm⟩
  intro z hz v
  exact (ear.adj z hz v).trans (or_congr_right or_comm)

theorem Ear.cl (ear : Ear U X p q) : Clique U X :=
  fun u hu v hv ne => (ear.adj u hu v).mpr (.inl ⟨hv, ne.symm⟩)

theorem Ear.hom (ear : Ear U X p q) :
    ∀ a ∈ X, ∀ b ∈ X, ∀ y, y ∉ X → (U a y ↔ U b y) := by
  intro a ha b hb y hy
  simp only [ear.adj a ha, ear.adj b hb, hy, false_and, false_or]

end GPInterval.Rank.Pair
