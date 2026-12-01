import Definitions.Def_Prove2MeOrientedTreeGP

open Prove2MeOrientedTreeGP

open scoped BigOperators

theorem Prove2MeOrientedTreeGP.minimum_chain_partition {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Orientation G E) :
    IsLeast {c | ∃ P : Finset (Finset V), ChainPartition E P ∧ c=∑ B ∈ P, min 2 B.card} (gp E) := by sorry
