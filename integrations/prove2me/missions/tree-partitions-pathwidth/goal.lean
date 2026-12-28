import Definitions.Def_Prove2MeTreePartitionWidth

open Prove2MeTreePartitionWidth

theorem Prove2MeTreePartitionWidth.upper_bound (k d n : ℕ) (hd : 1 ≤ d) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hp : PathWidthLE G k) (hdg : G.maxDegree ≤ d) :
    ∃ (q t : ℕ) (T : SimpleGraph (Fin q)), T.IsTree ∧
      InBlowup G T (74 * d * (k+1)) ∧ PathWidthLE T t ∧
      (t : ℝ) ≤ ((k : ℝ) + 1) * (1 + Real.logb 2 ((k : ℝ) + 2)) := by sorry
