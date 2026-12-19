import Conjectures.Asides.Xkcd2529Grouped

/-! # An exponential saving in the number of distinct marble sets -/

namespace MarbleWalk.Grouping
open Filter Slots Finset
noncomputable section

private theorem savings :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ N k, 0 < N → N*k = n →
      ((sets N k).card:ℝ) ≤ (space n).card * Real.exp (-d*n) := by
  obtain ⟨α,c,ha,hc,h⟩ := pattern_frequency
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let d := min c (α * Real.log 2 / 18)
  have hd : 0 < d := lt_min hc (by positivity)
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [h,(tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hd)).eventually
    (eventually_ge_atTop (2*Real.log 2))] with n hn he
  intro N k hN e
  subst n
  let n := N*k
  let r := ⌊α*n/18⌋₊
  have hr : 18*(r:ℝ) ≤ α*n := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 18)).mp (Nat.floor_le (by positivity))
  apply (finite_bound hN k r hr).trans
  let y := Real.exp (Real.log 2 - d*n)
  have h₁ : (space n).card / (2:ℝ)^r ≤ (space n).card * y := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold y
    conv => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,← Real.exp_neg]
    rw [Real.exp_le_exp]
    have hf : α*n/18 < (r:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [mul_lt_mul_of_pos_right hf hl,mul_le_mul_of_nonneg_right
      (show d ≤ α * Real.log 2 / 18 from min_le_right _ _) (Nat.cast_nonneg n)]
  have h₂ := hn (long N)
  rw [chance,div_le_iff₀ (count_pos _),mul_comm (Real.exp _)] at h₂
  have h₃ : Real.exp (-c*n) ≤ y := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (show d ≤ c from min_le_left _ _) (Nat.cast_nonneg n)]
  apply (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)))).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold y
  rw [← two_mul]
  conv => lhs; lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  change 2*Real.log 2 ≤ d/2*n at he
  linarith

/-- Even a small exponential overhead per set leaves an exponential saving.
The two constants are independent of N and k. -/
theorem distinct_bound :
    ∃ δ c : ℝ, 0 < δ ∧ δ < μ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ N k, 0 < N → N*k = n →
      ((sets N k).card:ℝ) * Real.exp (c*n) ≤ (μ-δ)^n := by
  obtain ⟨d,hd,h⟩ := savings
  let b := Real.exp (Real.log μ - d/2)
  have hm : 0 < μ := by unfold μ; positivity
  have hb : b < μ := by
    unfold b
    conv => rhs; rw [← Real.exp_log hm]
    rw [Real.exp_lt_exp]
    linarith
  refine ⟨μ-b,d/4,sub_pos.mpr hb,sub_lt_self _ (Real.exp_pos _),by positivity,?_⟩
  filter_upwards [h,log_growth.eventually_lt_const
    (show Real.log μ < Real.log μ+d/4 by linarith),eventually_gt_atTop (0:ℕ)] with n hn hg hn'
  intro N k hN e
  rw [sub_sub_cancel]
  apply (mul_le_mul_of_nonneg_right (hn N k hN e) (Real.exp_pos _).le).trans
  unfold b
  rw [← Real.exp_nat_mul,← Real.exp_log (count_pos n),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [div_lt_iff₀ (by positivity),logCount] at hg
  linarith

end
end MarbleWalk.Grouping
