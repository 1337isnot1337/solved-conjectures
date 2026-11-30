import Definitions.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower
open scoped BigOperators

theorem Prove2MeConjugatePower.ranked_cycles_poisson_dirichlet (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Filter.Tendsto (fun n : ℕ => ∑ π : Perm (n+1), wordMass (n+1) π * f (rankedCycles n π))
      Filter.atTop
      (nhds (∫ u, f (rankedSticks u)
        ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by sorry
