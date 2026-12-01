import Definitions.Def_Prove2MeRadialDirichlet

open Prove2MeRadialDirichlet

open scoped BigOperators

theorem Prove2MeRadialDirichlet.positive_kernel  :
    (∀ x : ℝ, 0 < x → 0 < radialKernel x) ∧
    Filter.Tendsto radialKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
