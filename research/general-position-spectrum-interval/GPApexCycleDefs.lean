import GPHamilton

/-! # The path left by opening the cycle at the neighbour of the leaf -/

namespace GPInterval.Rank.Pair.Top
open Finset

/-- A path beginning at the leaf z, through c, ending at b. The omitted
vertex a sees both c and b but misses the clique Y. The vertices of Y
have the same contacts on the path, including one strictly before b. -/
def LeafRoute {V : Type*} [Fintype V] [DecidableEq V]
    (U : Arcs V) (z c : V) (Y : Finset V) : Prop :=
  ∃ (a b : V) (r : V → ℕ),
    let W := univ \ insert a Y
    a ∉ Y ∧ z ≠ a ∧ z ∉ Y ∧ (∀ y ∈ Y, ¬ U a y) ∧
    PathOrder U W r ∧ z ∈ W ∧ r z = 0 ∧ c ∈ W ∧ r c = 1 ∧
    b ∈ W ∧ r b + 1 = W.card ∧ c ≠ b ∧ U c a ∧ U b a ∧
    (∀ w ∈ W, ∀ y ∈ Y, U w y → ∀ y' ∈ Y, U w y') ∧
    ∃ u ∈ W, u ≠ b ∧ ∀ y ∈ Y, U u y

end GPInterval.Rank.Pair.Top
