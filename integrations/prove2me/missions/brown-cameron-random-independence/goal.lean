import Definitions.Def_Prove2MeIndependenceRoots

open Prove2MeIndependenceRoots

open scoped BigOperators

theorem Prove2MeIndependenceRoots.instability_and_log_concavity (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    1 - Real.exp (-(1-p)^2) ≤ Filter.limsup (fun n : ℕ =>
      eventProbability n p HasPositiveRealPartRoot) Filter.atTop ∧
    1 - Real.exp (-(1-p)) ≤ Filter.limsup (fun n : ℕ =>
      eventProbability n p FailsLogConcavity) Filter.atTop := by sorry
