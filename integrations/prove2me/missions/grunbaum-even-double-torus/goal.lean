import Definitions.Def_Prove2MeDoubleTorusMinimum

open Equiv Function Relation

open Prove2MeDoubleTorusMinimum

theorem Prove2MeDoubleTorusMinimum.triangle_bound (n : ℕ) (σ α : Perm (Fin n))
    (hm : triangulation σ α) (hc : ¬ colorable σ α) :
    18 ≤ cycles (σ * α) := by sorry
