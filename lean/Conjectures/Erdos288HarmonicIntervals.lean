import Conjectures.Erdos288HarmonicIntervals.Corollaries
import Conjectures.Erdos288HarmonicIntervals.TotalOne
import Conjectures.Erdos288HarmonicIntervals.Estimates

/-!
# Erdős Problem 288: sums of reciprocals over two intervals

Formalization of `results/erdos-288-harmonic-intervals`.  Write
`recipSum a b = ∑_{j=a}^{b} 1/j`.

* `overlapping_integral_iff` (`Arith`): for overlapping intervals the total is an integer exactly
  for the five pairs with `a, b, c, d ≤ 2` (given Sylvester's theorem).
* `upper_length_lt`, `upper_dvd_lcmUpto`, `upper_end_le_lcmUpto` (`Arith`): the arithmetic
  lemmas for disjoint solutions.
* `eventually_scale` (`Main`): `log d > (log b)^{4/3}` for large disjoint solutions.
* `disjointSolutions_finite` (`Main`): **the main theorem**, for `6/7 < θ < 1`.
* `bounded_b_finite`, `disjointSolutions_finite_seven_eighths`, `power_range_finite`,
  `fixed_total_finite` (`Corollaries`) and `total_one_finite` (`TotalOne`).
* `small_solution`, `excess_supermodular`, `exists_unique_ratio_maximizer`,
  `ratio_max_bounds`, `shift_ratio_lower` (`Estimates`): ingredients of the separation proof.

Hypotheses: `SylvesterTheorem` (Sylvester 1892), `BakerHarmanPintz` (2001), `SanderBound`
(Sander 1994 extended to `n ≥ k^{3/2}` as the note uses it; the cited survey states it only
for `n > k^2`) and `SeparationTheorem`, the note's own separation
theorem, which is not formalized.  `total_one_finite` does not use `SeparationTheorem`: it
uses the repository's Lean-verified `HarmonicOvershoots.eventually_forall_lt_abs` instead.
The prime number theorem used in the note is replaced by a Chebyshev-type bound proved in
`PrimeCount`.
-/

namespace Erdos288HarmonicIntervals

open Finset

/-- Sanity check: `recipSum` on a small interval. -/
example : recipSum 1 3 = 11 / 6 := by simp [recipSum, Finset.sum_Icc_succ_top]; norm_num

/-- `recipSum` of an empty interval is zero. -/
example : recipSum 3 2 = 0 := by simp [recipSum]

/-- The total-one set of `total_one_finite` is nonempty: `1/2 + 1/3 + 1/6 = 1`. -/
theorem two_three_six_mem :
    ((2, 3, 6, 6) : ℕ × ℕ × ℕ × ℕ) ∈ {x : ℕ × ℕ × ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧
      x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
      recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = 1} := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp [recipSum, Finset.sum_Icc_succ_top]; norm_num

/-- `[1,3] ∪ [6,6]`: the total `11/6 + 1/6 = 2` is an integer as well. -/
example : recipSum 1 3 + recipSum 6 6 = 2 := by
  simp [recipSum, Finset.sum_Icc_succ_top]; norm_num

/-- The overlapping pair `([1,1],[1,2])` has non-integral total, as the theorem predicts. -/
example (hSyl : SylvesterTheorem) : ¬ ∃ m : ℤ, recipSum 1 1 + recipSum 1 2 = m := by
  rw [overlapping_integral_iff hSyl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩]
  decide

end Erdos288HarmonicIntervals
