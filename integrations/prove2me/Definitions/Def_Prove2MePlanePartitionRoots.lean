import Mathlib

namespace Prove2MePlanePartitionRoots

open scoped BigOperators

noncomputable def coefficient (x : ℝ) (n : ℕ) : ℝ := by
  classical
  exact Nat.strongRecOn n (fun m prev =>
    if h : m = 0 then 1 else
      x / (m : ℝ) * ∑ k : Fin m, prev (m-1-k.val) (by omega) *
        (∑ d ∈ (k.val+1).divisors, ((d : ℝ)^2)))

noncomputable def root (x : ℝ) (n : ℕ) : ℝ :=
  coefficient x n ^ (1/(n : ℝ))

end Prove2MePlanePartitionRoots
