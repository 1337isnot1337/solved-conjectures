import Definitions.Def_Prove2MeErdos23VegaTemplate

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

theorem Prove2MeErdos23VegaTemplate.weighted_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ c : V → Bool, badMass G w c ≤ (∑ v, w v)^2/25 := by sorry
