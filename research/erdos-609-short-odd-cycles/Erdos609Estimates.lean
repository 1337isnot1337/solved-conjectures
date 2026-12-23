import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Estimates for the uniform coefficient 23

The truncation loss and the sum of the moment bounds are estimated before
choosing any weights. All constants are independent of the graphs.
-/

namespace Erdos609ShortOddCycles
open Real Finset
noncomputable section

variable {k : ℕ}

lemma small_order (hk : 1 ≤ k) (hl : k < 12) :
    2 ^ k + 1 ≤ 23 * k ^ 2 := by
  interval_cases k <;> norm_num

def slots (k : ℕ) : ℕ := 2 ^ (k - 6)

lemma slots_eq (hk : 12 ≤ k) : 2 ^ k = 64 * slots k := by
  unfold slots
  rw [← show (2 : ℕ) ^ 6 = 64 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega : 6 ≤ k)]

private lemma size_lower (hk : 12 ≤ k) : (4096 : ℝ) ≤ 2 ^ k := by
  exact le_trans (by norm_num : (4096 : ℝ) ≤ 2 ^ 12)
    (pow_le_pow_right₀ (by norm_num) hk)

/-- Cut off the bottom of each uniform interval. -/
def cutoff (k : ℕ) : ℝ := 3 / 2 ^ k

lemma cutoff_pos (k : ℕ) : 0 < cutoff k := by unfold cutoff; positivity

lemma cutoff_le (hk : 12 ≤ k) : cutoff k ≤ 1 := by
  rw [cutoff, div_le_iff₀ (by positivity)]
  linarith [size_lower hk]

lemma truncation_loss (hk : 12 ≤ k) : ((slots k : ℝ) + 1) * cutoff k ≤ 1 / 21 := by
  have he : (2 : ℝ) ^ k = 64 * slots k := by exact_mod_cast slots_eq hk
  rw [cutoff, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [size_lower hk]

lemma moment_budget (hk : 12 ≤ k) :
    ((2 : ℝ) ^ k + 1) * (11 / 3) ^ k < (20 / 21) ^ k * exp (817 * k / 400) := by
  have e : (1541 : ℝ) / 200 ≤ exp (817 / 400) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 817 / 400) 10)
    norm_num [sum_range_succ, Nat.factorial]
  have aux : ((2 : ℝ) ^ k + 1) * (11 / 3) ^ k < (20 / 21 * (1541 / 200) : ℝ) ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ, pow_succ, pow_succ]
      linarith [show 0 < (11 / 3 : ℝ) ^ k by positivity,
        show 0 < (20 / 21 * (1541 / 200) : ℝ) ^ k by positivity]
  rw [show 817 * (k : ℝ) / 400 = k * (817 / 400 : ℝ) by ring, exp_nat_mul, ← mul_pow]
  exact aux.trans_le (pow_le_pow_left₀ (by norm_num)
    (mul_le_mul_of_nonneg_left e (by norm_num)) k)

/-- Square root of the geometric damping factor. -/
def decay (k : ℕ) : ℝ := exp (-(50 / (829 * (k : ℝ))))

lemma decay_pos (k : ℕ) : 0 < decay k := exp_pos _
lemma decay_le (k : ℕ) : decay k ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- A centre within 128 steps contributes a raw squared label of at least 1/4. -/
lemma near_term (hk : 12 ≤ k) : (1 : ℝ) / 2 ≤ decay k ^ 128 := by
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have h : 128 * (50 / (829 * (k : ℝ))) ≤ 2 / 3 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he := Real.exp_bound' (x := 2 / 3) (by norm_num) (by norm_num) (n := 4) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at he
  unfold decay
  rw [← exp_nat_mul, mul_neg, exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  norm_num only [Nat.cast_ofNat]
  exact (Real.exp_le_exp.mpr h).trans (by linarith : exp (2 / 3) ≤ 2)

private lemma tail_bound (hk : 12 ≤ k) :
    decay k ^ (23 * k ^ 2) ≤ 1 / ((2 : ℝ) ^ k) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h : (4 : ℝ) ≤ exp (1150 / 829) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1150 / 829) 8)
    norm_num [sum_range_succ, Nat.factorial]
  unfold decay
  rw [← exp_nat_mul]
  push_cast
  rw [show 23 * (k : ℝ) ^ 2 * -(50 / (829 * k)) = -(k * (1150 / 829)) by field_simp; norm_num,
    exp_neg, exp_nat_mul, inv_eq_one_div, ← pow_mul, mul_comm k, pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num; exact h) k)

lemma far_term (hk : 12 ≤ k) :
    decay k ^ (23 * k ^ 2) ≤ cutoff k ^ 2 / 9 := by
  refine (tail_bound hk).trans ?_
  rw [cutoff, div_pow]
  field_simp
  norm_num

lemma far_small (hk : 12 ≤ k) : decay k ^ (23 * k ^ 2) ≤ 1 / 1000 := by
  refine (tail_bound hk).trans (one_div_le_one_div_of_le (by norm_num) ?_)
  nlinarith [size_lower hk]

private lemma exp_difference {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1 / 190) :
    exp x - exp (-x) ≤ 2 * (1001 / 1000) * x := by
  have hp := Real.exp_bound (x := x) (by rw [abs_of_nonneg h]; linarith) (n := 3) (by decide)
  have hm := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg h]; linarith)
    (n := 3) (by decide)
  rw [abs_neg x] at hm
  norm_num [sum_range_succ, Nat.factorial, abs_of_nonneg h] at hp hm
  have h2 := pow_le_pow_left₀ h h' 2
  linarith [(abs_le.mp hp).2, (abs_le.mp hm).1, mul_le_mul_of_nonneg_right h2 h]

lemma beta_cost (hk : 12 ≤ k) :
    (1 - decay k ^ 2) / decay k ≤ 2 * (1001 / 1000) * 50 / (829 * k) := by
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set x := 50 / (829 * (k : ℝ)) with hx
  have h : x ≤ 1 / 190 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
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
