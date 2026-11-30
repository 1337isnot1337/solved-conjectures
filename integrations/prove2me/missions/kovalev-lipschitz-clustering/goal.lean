import Definitions.Def_Prove2MeLipschitzClustering

open Prove2MeLipschitzClustering

open scoped BigOperators

theorem Prove2MeLipschitzClustering.linear_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ r : FiniteCluster E n → FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (2 + 32 * ((n : ℝ)-1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E) := by sorry
