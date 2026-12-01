import Definitions.Def_Prove2MeOrientedTreeGP

open Prove2MeOrientedTreeGP

open scoped BigOperators

theorem Prove2MeOrientedTreeGP.weighted_edge_labels {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Orientation G E) (k : ℕ) (hk : 1 ≤ k) (w : V → ℝ) :
    sSup {x | ∃ S : Finset V, PathCapacity E k S ∧ x=∑ v ∈ S, w v} =
    sSup {x | ∃ a b : V → ℕ, EdgeLabels E k a b ∧ x=∑ v, w v*((b v-a v : ℕ) : ℝ)} := by sorry
