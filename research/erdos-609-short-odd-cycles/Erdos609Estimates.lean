import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Estimates for the coefficient 64

The truncation loss and the sum of the moment bounds are estimated before
choosing any weights. All constants are independent of the graphs.
-/

namespace Erdos609ShortOddCycles
open Real Finset
noncomputable section

variable {k : ℕ}

lemma small_order (hk : 1 ≤ k) (hl : k < 14) : 2 ^ k + 1 ≤ 64 * k ^ 2 := by
  interval_cases k <;> norm_num

lemma truncation_loss (hk : 14 ≤ k) :
    (k : ℝ) * (2 ^ k + 1) * exp (-(k : ℝ)) ≤ 1 / 4 := by
  have e : (27 : ℝ)/10 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have aux : 4 * (k : ℝ) * (2 ^ k + 1) ≤ (27 / 10 : ℝ) ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (14 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      rw [pow_succ, pow_succ]
      have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
      linarith [mul_le_mul_of_nonneg_right hk' h2]
  have h := aux.trans (pow_le_pow_left₀ (by norm_num) e k)
  rw [← Real.exp_nat_mul, mul_one] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

lemma moment_budget (hk : 14 ≤ k) :
    ((2 : ℝ) ^ k + 1) * (15 / 4) ^ k < 3 / 4 * exp (17 * k / 8) := by
  have e : (83 : ℝ)/10 ≤ exp (17 / 8) := by
    have e1 : (2718 : ℝ)/1000 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have e2 := pow_le_pow_left₀ (by norm_num) e1 2
    rw [show (17 : ℝ)/8 = 1 + 1 + 1 / 8 by norm_num, exp_add, exp_add, ← sq]
    have e3 := Real.add_one_le_exp (1 / 8)
    exact le_trans (by norm_num : (83 : ℝ)/10 ≤ (2718 / 1000) ^ 2 * (1 / 8 + 1))
      (mul_le_mul e2 e3 (by norm_num) (sq_nonneg _))
  have aux : ((2 : ℝ) ^ k + 1) * (15 / 4) ^ k < 3 / 4 * (83 / 10 : ℝ) ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ, pow_succ, pow_succ]
      linarith [show 0 < (15 / 4 : ℝ) ^ k by positivity, show 0 < (83 / 10 : ℝ) ^ k by positivity]
  rw [show 17 * (k : ℝ) / 8 = k * (17 / 8 : ℝ) by ring, exp_nat_mul]
  exact aux.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) e k)
    (by norm_num))

/-- Square root of the geometric damping factor. -/
def decay (k : ℕ) : ℝ := exp (-(1 / (26 * (k : ℝ))))

lemma decay_pos (k : ℕ) : 0 < decay k := exp_pos _
lemma decay_le (k : ℕ) : decay k ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma far_term (hk : 14 ≤ k) :
    decay k ^ (2 * (32 * k ^ 2)) ≤ exp (-(k : ℝ)) ^ 2 / 400 := by
  have hk' : (14 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h400 : (400 : ℝ) ≤ exp 6 := by
    have e1 : (2718 : ℝ)/1000 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h := pow_le_pow_left₀ (by norm_num) e1 6
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  unfold decay
  rw [← exp_nat_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 400)]
  refine (mul_le_mul_of_nonneg_left h400 (exp_pos _).le).trans ?_
  rw [← exp_add, sq (exp _), ← exp_add, exp_le_exp]
  push_cast
  field_simp
  nlinarith

private lemma exp_difference {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1 / 364) :
    exp x - exp (-x) ≤ 2 * (1001 / 1000) * x := by
  have hp := Real.exp_bound (x := x) (by rw [abs_of_nonneg h]; linarith) (n := 3) (by decide)
  have hm := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h]; linarith)
    (n := 3) (by decide)
  rw [abs_neg x] at hm
  norm_num [sum_range_succ, Nat.factorial, abs_of_nonneg h] at hp hm
  have h2 := pow_le_pow_left₀ h h' 2
  linarith [(abs_le.mp hp).2, (abs_le.mp hm).1, mul_le_mul_of_nonneg_right h2 h]

lemma beta_cost (hk : 14 ≤ k) :
    (1 - decay k ^ 2) / decay k ≤ 2 * (1001 / 1000) / (26 * k) := by
  have hk' : (14 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set x := 1 / (26 * (k : ℝ)) with hx
  have h : x ≤ 1 / 364 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he : decay k * exp x = 1 := by
    change exp (-x) * exp x = 1
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hd : (1 - decay k ^ 2) / decay k = exp x - exp (-x) := by
    rw [div_eq_iff (decay_pos k).ne']
    change 1 - decay k ^ 2 = (exp x - decay k) * decay k
    nlinarith
  rw [hd]
  exact (exp_difference (by rw [hx]; positivity) h).trans_eq (by rw [hx]; ring)

end
end Erdos609ShortOddCycles
