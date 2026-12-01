import Definitions.Def_Prove2MeWaringGapSymmetry

open Prove2MeWaringGapSymmetry

open scoped BigOperators

theorem Prove2MeWaringGapSymmetry.both_counterexamples (e : ℕ) (_he : e = 64 ∨ e = 128) :
    ∃ (F t : ℕ) (B : List ℕ),
      Stabilizes e B ∧ B.Nodup ∧ F ∈ B ∧ (∀ n ∈ B, n ≤ F) ∧
        t < F ∧ t ∈ B ∧ F-t ∈ B ∧ F+1 < 2*B.length := by sorry
