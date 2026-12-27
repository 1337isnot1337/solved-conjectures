import GPTwoCut

/-! # Three separating vertices along a Hamilton path -/

namespace GPInterval.Rank.Pair
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing S leaves no edge joining C to its complement. -/
def ThreeSplit (U : Arcs V) (C S : Finset V) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, U x y → (x ∈ C ↔ y ∈ C)

/-- Read the Hamilton path as I, p, M, q, N, z, J. -/
structure ThreeCut (U : Arcs V) (r : V → ℕ) (I M N J : Finset V)
    (p q z : V) (C : Finset V) : Prop where
  ord : PathOrder U univ r
  pq : r p < r q
  qz : r q < r z
  fst : ∀ v, v ∈ I ↔ r v < r p
  mid : ∀ v, v ∈ M ↔ r p < r v ∧ r v < r q
  nxt : ∀ v, v ∈ N ↔ r q < r v ∧ r v < r z
  lst : ∀ v, v ∈ J ↔ r z < r v
  split : ThreeSplit U C {p,q,z}
  ci : I ⊆ C
  cj : Disjoint J C
  left : ContainsP3 U I
  right : ContainsP3 U J

/-- A spanning path of the union visits all of P before entering L. -/
def ThreeExt (U : Arcs V) (P L : Finset V) : Prop :=
  ∃ s, PathOrder U (P ∪ L) s ∧ ∀ x ∈ P, ∀ y ∈ L, s x < s y

/-- A path with specified vertex set and endpoints. -/
def ThreePath (U : Arcs V) (P : Finset V) (x y : V) : Prop :=
  ∃ s, PathOrder U P s ∧ x ∈ P ∧ y ∈ P ∧ s x = 0 ∧ s y + 1 = P.card

/-- Forcing this order off P leaves at least four selections on P. -/
def ThreeLoss (U : Arcs V) (P : Finset V) (t : ℕ) : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧
    ∀ T ⊆ univ \ P, ∀ D, Orients U D → TransitiveOn D T →
      (∀ x ∈ T, ∀ y ∈ T, D x y → f x < f y) → T.card + 2 < t

/-- An induced three-vertex path with all three vertices in I. -/
def ThreeTriple (U : Arcs V) (I : Finset V) (a b c : V) : Prop :=
  a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c

/-- Two distinct separator contacts, one at each end of the triple. -/
def ThreeEnds (U : Arcs V) (S : Finset V) (a b c : V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ U a x ∧ U c y ∧
    (∀ w ∈ S, U a w → w = x) ∧ (∀ w ∈ S, ¬ U b w) ∧ (∀ w ∈ S, U c w → w = y)

end GPInterval.Rank.Pair
