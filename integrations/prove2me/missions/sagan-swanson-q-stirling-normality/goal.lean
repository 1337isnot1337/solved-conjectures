import Definitions.Def_Prove2MeQStirlingNormality

open Prove2MeQStirlingNormality

open scoped BigOperators

theorem Prove2MeQStirlingNormality.four_normal_limits (N K : ℕ → ℕ) (hle : ∀ j, K j ≤ N j)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (hK : Filter.Tendsto K Filter.atTop Filter.atTop)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hr : Filter.Tendsto (fun j => (K j : ℝ)/(N j : ℝ)) Filter.atTop (nhds α))
    (family : Fin 4) (x : ℝ) :
    Filter.Tendsto (fun j => standardizedCDF (stirling family (N j) (K j)) x)
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal)) := by sorry
