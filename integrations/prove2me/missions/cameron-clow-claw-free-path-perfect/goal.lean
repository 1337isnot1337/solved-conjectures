import Definitions.Def_Prove2MeClawPathPerfect

open Prove2MeClawPathPerfect

open scoped BigOperators

theorem Prove2MeClawPathPerfect.claw_counterexample  :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (¬ Induces G claw) ∧
      G.chromaticNumber = 4 ∧ pathSpan G = 3 := by sorry
