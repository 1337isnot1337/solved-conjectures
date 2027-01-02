import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Rational enclosures of the constants in the Shapiro notes

This file proves every inequality checked by `constants()` in `check_uniform.py`. Write
`φ = (1 + √5) / 2` (Mathlib's `Real.goldenRatio`), `a = log φ` and `b = √(φ / 2)`.

* `sharp_positive_coeff_bounds`: `0.642 < (1 - φ⁻²) / (2a) < 0.643`;
* `sharp_signed_coeff_bounds`: `0.793 < (1 - φ⁻¹) / a < 0.794`;
* `signed_separated_coeff_bounds`: `0.713 < b (1 - φ⁻¹) / a < 0.715`;
* `quadratic_signed_bound` and `quadratic_positive_bound`: with `L = log (1 + √2)`,
  `1/2 + (1 - log 2) / (2L) < 0.675` and `1/2 + (1 - log 2) / (4L) < 0.588`;
* `log_gold_gt` (`0.46 < a`) and `two_log_two_lt` (`2 log 2 < 3a`);
* `stirling_base_bound`: `2 (ρ - η) e^{1 - η} > 6/5` for `ρ = 23/100`, `η = 1/1000`.

It also records `two_sinh_log_gold : 2 sinh a = 1`, used in the height inequality.
-/

namespace Erdos951Shapiro

open Real Finset

open scoped goldenRatio

/-- Upper bound for `exp` from its Taylor polynomial (Mathlib's `Real.exp_bound`). -/
theorem exp_lt_of_taylor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) (hn : 0 < n) {c : ℝ}
    (h : (∑ i ∈ range n, x ^ i / (i.factorial : ℝ)) +
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) < c) : exp x < c := by
  have := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) hn
  rw [abs_of_nonneg h0] at this
  have := (abs_le.mp this).2
  linarith

/-- Lower bound for `exp` from its Taylor polynomial (Mathlib's `Real.exp_bound`). -/
theorem lt_exp_of_taylor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) (hn : 0 < n) {c : ℝ}
    (h : c < (∑ i ∈ range n, x ^ i / (i.factorial : ℝ)) -
      x ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) : c < exp x := by
  have := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) hn
  rw [abs_of_nonneg h0] at this
  have := (abs_le.mp this).1
  linarith

theorem sqrt5_gt : (2.2360679 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt5_lt : √5 < (2.236068 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem gold_gt : (1.61803395 : ℝ) < φ := by
  have := sqrt5_gt; unfold goldenRatio; linarith

theorem gold_lt : φ < (1.618034 : ℝ) := by
  have := sqrt5_lt; unfold goldenRatio; linarith

theorem exp_4811_lt : exp (0.4811 : ℝ) < 1.6179 :=
  exp_lt_of_taylor (by norm_num) (by norm_num) 8 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem lt_exp_4813 : (1.6181 : ℝ) < exp 0.4813 :=
  lt_exp_of_taylor (by norm_num) (by norm_num) 8 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- `0.4811 < log φ`. -/
theorem log_gold_gt' : (0.4811 : ℝ) < log φ := by
  rw [Real.lt_log_iff_exp_lt goldenRatio_pos]
  have := gold_gt; have := exp_4811_lt; linarith

/-- `log φ < 0.4813`. -/
theorem log_gold_lt : log φ < (0.4813 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp goldenRatio_pos]
  have := gold_lt; have := lt_exp_4813; linarith

theorem log_gold_gt : (0.46 : ℝ) < log φ := by
  have := log_gold_gt'; linarith

/-- `2 log 2 < 3 log φ`. -/
theorem two_log_two_lt : 2 * log 2 < 3 * log φ := by
  have := log_gold_gt'; have := Real.log_two_lt_d9; linarith

/-- `2 sinh (log φ) = 1`. -/
theorem two_sinh_log_gold : 2 * sinh (log φ) = 1 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log goldenRatio_pos, inv_goldenRatio]
  have : φ + ψ = 1 := goldenRatio_add_goldenConj
  linarith

theorem one_sub_inv_gold_sq : 1 - (φ ^ 2)⁻¹ = φ - 1 := by
  have h : (φ ^ 2)⁻¹ = 2 - φ := by
    apply inv_eq_of_mul_eq_one_right
    rw [goldenRatio_sq]; nlinarith [goldenRatio_sq]
  rw [h]; ring

theorem one_sub_inv_gold : 1 - φ⁻¹ = 2 - φ := by
  rw [inv_goldenRatio]; have : φ + ψ = 1 := goldenRatio_add_goldenConj; linarith

/-- The sharp positive coefficient: `0.642 < (1 - φ⁻²) / (2 log φ) < 0.643`. -/
theorem sharp_positive_coeff_bounds :
    (0.642 : ℝ) < (1 - (φ ^ 2)⁻¹) / (2 * log φ) ∧
      (1 - (φ ^ 2)⁻¹) / (2 * log φ) < 0.643 := by
  rw [one_sub_inv_gold_sq]
  have h1 := gold_gt; have h2 := gold_lt; have h3 := log_gold_gt'; have h4 := log_gold_lt
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- The sharp signed coefficient: `0.793 < (1 - φ⁻¹) / log φ < 0.794`. -/
theorem sharp_signed_coeff_bounds :
    (0.793 : ℝ) < (1 - φ⁻¹) / log φ ∧ (1 - φ⁻¹) / log φ < 0.794 := by
  rw [one_sub_inv_gold]
  have h1 := gold_gt; have h2 := gold_lt; have h3 := log_gold_gt'; have h4 := log_gold_lt
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem sqrt_half_gold_gt : (0.89945 : ℝ) < √(φ / 2) := by
  rw [Real.lt_sqrt (by norm_num)]; have := gold_gt; linarith

theorem sqrt_half_gold_lt : √(φ / 2) < (0.89946 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; have := gold_lt; linarith

/-- The separated signed construction: `0.713 < √(φ/2) (1 - φ⁻¹) / log φ < 0.715`. -/
theorem signed_separated_coeff_bounds :
    (0.713 : ℝ) < √(φ / 2) * (1 - φ⁻¹) / log φ ∧
      √(φ / 2) * (1 - φ⁻¹) / log φ < 0.715 := by
  rw [one_sub_inv_gold]
  have h1 := gold_gt; have h2 := gold_lt; have h3 := log_gold_gt'; have h4 := log_gold_lt
  have h5 := sqrt_half_gold_gt; have h6 := sqrt_half_gold_lt
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem exp_8813_lt : exp (0.8813 : ℝ) < 2.4141 :=
  exp_lt_of_taylor (by norm_num) (by norm_num) 10 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- `0.8813 < log (1 + √2)`. -/
theorem log_one_add_sqrt2_gt : (0.8813 : ℝ) < log (1 + √2) := by
  have hs : (1.4142 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have := exp_8813_lt; linarith

/-- The real quadratic signed bound `1/2 + (1 - log 2) / (2 log (1 + √2)) < 0.675`. -/
theorem quadratic_signed_bound :
    1 / 2 + (1 - log 2) / (2 * log (1 + √2)) < (0.675 : ℝ) := by
  have h1 := log_one_add_sqrt2_gt; have h2 := Real.log_two_gt_d9
  have : (1 - log 2) / (2 * log (1 + √2)) < 0.175 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- The real quadratic positive bound `1/2 + (1 - log 2) / (4 log (1 + √2)) < 0.588`. -/
theorem quadratic_positive_bound :
    1 / 2 + (1 - log 2) / (4 * log (1 + √2)) < (0.588 : ℝ) := by
  have h1 := log_one_add_sqrt2_gt; have h2 := Real.log_two_gt_d9
  have : (1 - log 2) / (4 * log (1 + √2)) < 0.088 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith

theorem lt_exp_0999 : (2.7 : ℝ) < exp 0.999 :=
  lt_exp_of_taylor (by norm_num) (by norm_num) 8 (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- The Stirling base: `2 (ρ - η) e^{1 - η} > 6/5` with `ρ = 23/100`, `η = 1/1000`. -/
theorem stirling_base_bound :
    (6 / 5 : ℝ) < 2 * (23 / 100 - 1 / 1000) * exp (1 - 1 / 1000) := by
  have := lt_exp_0999
  have h : (1 : ℝ) - 1 / 1000 = 0.999 := by norm_num
  rw [h]; linarith

end Erdos951Shapiro
