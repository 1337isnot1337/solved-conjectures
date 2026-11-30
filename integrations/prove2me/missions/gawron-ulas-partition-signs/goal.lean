import Definitions.Def_Prove2MePartitionSigns

open Prove2MePartitionSigns

open scoped BigOperators

theorem Prove2MePartitionSigns.nonperiodic_signs  :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N,
      (signedCount (n+q)).sign = (signedCount n).sign := by sorry
