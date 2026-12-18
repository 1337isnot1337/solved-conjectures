import Conjectures.Erdos1095FiniteClassificationThrough5566
import Conjectures.Erdos1095Estimate

/-!
# Erdős–Selfridge least common multiples

The exact classification holds through 5566 without analytic assumptions.
For the large range the remaining prime estimate is explicit. The gap
between the two ranges is a separate finite obligation.
-/

namespace Prove2MeErdos1095

theorem through_5566 (k : ℕ) (h : 2 ≤ k) (hk : k ≤ 5566) :
    (∃ n : ℕ, k + 1 < n ∧ n < (Finset.Icc 1 k).lcm id ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 :=
  ErdosSelfridgeInterval.Compact.witness_through_5566_iff h hk

theorem large_of_psi_bound
    (hψ : ∀ x : ℝ, 100000000 ≤ x → |Chebyshev.psi x - x| ≤ x / (40 * Real.log x))
    (k : ℕ) (h : 104000000 ≤ k) :
    ∃ n : ℕ, k + 1 < n ∧ n < (Finset.Icc 1 k).lcm id ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p :=
  LCMWitness.Erdos1095.Effective.witness_of_schoenfeld hψ k h

end Prove2MeErdos1095
