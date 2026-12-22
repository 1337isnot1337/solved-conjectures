import Definitions.Def_Prove2MeTableauLocal

open scoped Classical
open Filter Topology

open Prove2MeTableauLocal

theorem Prove2MeTableauLocal.uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Diagram, straight s → 0 < sd s → ∀ k : ℤ,
      |((((tabs s).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s).card) -
        Real.exp (-(((k : ℝ) - avg s)^2) / (2 * (sd s)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s)| ≤ C / (sd s * ((s.card - longest s : ℕ) : ℝ)) := by sorry
