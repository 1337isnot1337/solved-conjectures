import GPDualMiddle
import GPComponentSmall

/-!
# The remaining configuration of a separating pair

Read a Hamilton order as I, p, M, q, B. There is an edge from M to I
and none from either piece to B. No condition is imposed on the edge pq.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Scattered (U : Arcs V) (r : V → ℕ) (I M B : Finset V) (p q : V) : Prop where
  ord : PathOrder U univ r
  left : 1 ≤ r p
  gap : r p + 1 < r q
  right : 1 ≤ reverseRank r q
  fst : I = front r (r p)
  mid : ∀ v, v ∈ M ↔ r p < r v ∧ r v < r q
  snd : B = front (reverseRank r) (reverseRank r q)
  hit : ∃ x ∈ M, ∃ y ∈ I, U x y
  sep : ∀ x ∈ I ∪ M, ∀ y ∈ B, ¬ U x y

end GPInterval.Rank.Pair
