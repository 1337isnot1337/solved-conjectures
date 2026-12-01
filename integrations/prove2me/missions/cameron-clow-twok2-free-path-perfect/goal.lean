import Definitions.Def_Prove2MeTwoKTwoPathPerfect

open Prove2MeTwoKTwoPathPerfect

open scoped BigOperators

theorem Prove2MeTwoKTwoPathPerfect.counterfamily (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
      (¬ Induces G twoEdges) ∧ (¬ Induces G fivePath) ∧
        G.chromaticNumber = pathSpan G + 1 := by sorry
