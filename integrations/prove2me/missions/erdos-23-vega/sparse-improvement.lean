import Definitions.Def_Prove2MeErdos23VegaTemplate

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

theorem Prove2MeErdos23VegaTemplate.sparse_improvement {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (ht : (∑ v, w v)=1)
    (he : badMass G w (fun _ => false) ≤ 4/25) :
    ∃ c : V → Bool, badMass G w c ≤ 399/10000 := by sorry
