import Definitions.Def_Prove2MeErdos85AffinePolarityBarrier

open Prove2MeErdos85AffinePolarityBarrier

open scoped BigOperators

theorem Prove2MeErdos85AffinePolarityBarrier.affine_deletion_barrier {F : Type*} [Field F] [Fintype F] (k : ℕ) (hF : Fintype.card F=2^k)
    (hq : 1024 ≤ Fintype.card F) (G : SimpleGraph (F × F))
    (hreg : ∀ x, Set.ncard (G.neighborSet x)=Fintype.card F) (hfree : FourCycleFree G) :
    (Fintype.card F : ℝ)^((3 : ℝ)/2)/100 <
      (Set.ncard ((polarity F).edgeSet \ G.edgeSet) : ℝ) := by sorry
