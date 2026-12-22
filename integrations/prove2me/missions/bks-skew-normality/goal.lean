import Definitions.Def_Prove2MeSkewMajor

open scoped Classical
open Filter Topology

open Prove2MeSkewMajor

theorem Prove2MeSkewMajor.normal_iff (s : ℕ → Diagram) (hs : ∀ n, skew (s n))
    (hv : ∀ᶠ n in atTop, 0 < sd (s n)) :
    (∀ x : ℝ, Tendsto (fun n => cdf (s n) x) atTop
      (𝓝 (∫ t in Set.Iic x, Real.exp (-(t^2) / 2) / Real.sqrt (2 * Real.pi)))) ↔
    Tendsto (fun n => (s n).card - longest (s n)) atTop atTop := by sorry
