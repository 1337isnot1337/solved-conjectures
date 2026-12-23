import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Estimates for the refined odd-cycle bound

The truncation loss and the sum of the moment bounds are estimated before
choosing any weights. All constants are independent of the graphs.
-/

namespace Erdos609ShortOddCycles
open Real Finset
noncomputable section

variable {k : ℕ}

lemma small_order (hk : 1 ≤ k) (hl : k < 13) :
    2 ^ k + 1 ≤ min (32 * k ^ 2) (24 * k ^ 2 + 104 * k) := by
  interval_cases k <;> norm_num

/-- Cut off the bottom of each uniform interval. -/
def cutoff (k : ℕ) : ℝ := 1 / (14 * (2 ^ k + 1))

lemma cutoff_pos (k : ℕ) : 0 < cutoff k := by unfold cutoff; positivity

lemma cutoff_le (k : ℕ) : cutoff k ≤ 1 := by
  rw [cutoff, div_le_iff₀ (by positivity)]
  linarith [show (0 : ℝ) ≤ 2 ^ k by positivity]

lemma truncation_loss (k : ℕ) : ((2 : ℝ) ^ k + 1) * cutoff k ≤ 1 / 14 := by
  unfold cutoff
  apply le_of_eq
  field_simp

lemma moment_budget (hk : 13 ≤ k) :
    ((2 : ℝ) ^ k + 1) * (15 / 4) ^ k < (13 / 14) ^ k * exp (419 * k / 200) := by
  have e : (81 : ℝ) / 10 ≤ exp (419 / 200) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 419 / 200) 8)
    norm_num [sum_range_succ, Nat.factorial]
  have aux : ((2 : ℝ) ^ k + 1) * (15 / 4) ^ k < (13 / 14 * (81 / 10) : ℝ) ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ, pow_succ, pow_succ]
      linarith [show 0 < (15 / 4 : ℝ) ^ k by positivity,
        show 0 < (13 / 14 * (81 / 10) : ℝ) ^ k by positivity]
  rw [show 419 * (k : ℝ) / 200 = k * (419 / 200 : ℝ) by ring, exp_nat_mul, ← mul_pow]
  exact aux.trans_le (pow_le_pow_left₀ (by norm_num)
    (mul_le_mul_of_nonneg_left e (by norm_num)) k)

/-- Square root of the geometric damping factor. -/
def decay (k : ℕ) : ℝ := exp (-(1 / (17 * (k : ℝ))))

lemma decay_pos (k : ℕ) : 0 < decay k := exp_pos _
lemma decay_le (k : ℕ) : decay k ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma decay_lower (hk : 13 ≤ k) : (9 : ℝ) / 10 ≤ decay k ^ 2 := by
  have hk' : (13 : ℝ) ≤ k := by exact_mod_cast hk
  have h : 1 / (17 * (k : ℝ)) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp : (99 : ℝ) / 100 ≤ decay k := by
    unfold decay
    linarith [Real.add_one_le_exp (-(1 / (17 * (k : ℝ))))]
  nlinarith

private lemma tail_growth (hk : 13 ≤ k) :
    3 * (14 * ((2 : ℝ) ^ k + 1)) ^ 2 ≤ exp ((24 * k + 104) / 17) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : (131 : ℝ) / 20 ≤ exp (32 / 17) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32 / 17) 8)
      norm_num [sum_range_succ, Nat.factorial]
    have h' := pow_le_pow_left₀ (by norm_num) h 13
    rw [← exp_nat_mul] at h'
    norm_num at h' ⊢
    exact le_trans (by norm_num) h'
  | succ k hk ih =>
    have h : (4 : ℝ) ≤ exp (24 / 17) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 17) 5)
      norm_num [sum_range_succ, Nat.factorial]
    push_cast
    rw [show (24 * ((k : ℝ) + 1) + 104) / 17 = (24 * k + 104) / 17 + 24 / 17 by ring,
      exp_add, pow_succ (2 : ℝ) k]
    refine le_trans ?_ (mul_le_mul ih h (by norm_num) (exp_pos _).le)
    nlinarith [show (0 : ℝ) ≤ 2 ^ k by positivity]

lemma far_term (hk : 13 ≤ k) :
    decay k ^ (24 * k ^ 2 + 104 * k) ≤ cutoff k ^ 2 / 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold decay cutoff
  rw [← exp_nat_mul]
  push_cast
  rw [show (24 * (k : ℝ) ^ 2 + 104 * k) * -(1 / (17 * k)) = -((24 * k + 104) / 17)
    by field_simp, exp_neg, inv_eq_one_div, div_pow, one_pow]
  have h := tail_growth hk
  field_simp
  linarith

private lemma exp_difference {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1 / 221) :
    exp x - exp (-x) ≤ 2 * (1001 / 1000) * x := by
  have hp := Real.exp_bound (x := x) (by rw [abs_of_nonneg h]; linarith) (n := 3) (by decide)
  have hm := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h]; linarith)
    (n := 3) (by decide)
  rw [abs_neg x] at hm
  norm_num [sum_range_succ, Nat.factorial, abs_of_nonneg h] at hp hm
  have h2 := pow_le_pow_left₀ h h' 2
  linarith [(abs_le.mp hp).2, (abs_le.mp hm).1, mul_le_mul_of_nonneg_right h2 h]

lemma beta_cost (hk : 13 ≤ k) :
    (1 - decay k ^ 2) / decay k ≤ 2 * (1001 / 1000) / (17 * k) := by
  have hk' : (13 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set x := 1 / (17 * (k : ℝ)) with hx
  have h : x ≤ 1 / 221 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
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
