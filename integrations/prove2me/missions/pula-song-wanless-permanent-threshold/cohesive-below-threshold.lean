import Definitions.Def_Prove2MePermanentFace

open Prove2MePermanentFace

open scoped BigOperators

theorem Prove2MePermanentFace.cohesive_below_threshold (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (n : ℝ) < (m : ℝ) + Real.sqrt m) :
    ∃ A, Face m n A ∧ (∀ i j, Allowed n i j → 0 < A i j) ∧
      ∀ B, Face m n B → Matrix.permanent A ≤ Matrix.permanent B := by sorry
