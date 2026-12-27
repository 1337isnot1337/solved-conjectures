import Definitions.Def_Prove2MeErdosTuranConjugacyClassOrders

open Filter Prove2MeErdosTuranConjugacyClassOrders
open scoped Topology

theorem Prove2MeErdosTuranConjugacyClassOrders.prime_power_limit (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (Nat.card {μ : Nat.Partition n // CoversPrimePowers x μ} : ℝ) /
        (Nat.card (Nat.Partition n) : ℝ))
      atTop (𝓝 (Real.exp (-(8 * Real.sqrt Real.pi * Real.exp (-x / 2))))) := by sorry
