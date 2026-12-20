import Conjectures.FourierListBasic

/-! A logarithmic stopping time for the information loss in Lemma 8.
Index t counts the observations after the first transition, so the
corresponding walk has length t + 1. -/

namespace FourierDim.Info
open Real Filter Topology
noncomputable section

def steps (n : ℕ) : ℕ := ⌈500 * log (n:ℝ) / 0.0000625⌉₊

theorem eventually_steps :
    ∀ᶠ n : ℕ in atTop, (steps n : ℝ) ≤ 8000001 * log n := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n h
  change 1 ≤ log (n:ℝ) at h
  have b : (steps n : ℝ) < 500 * log n / 0.0000625 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [div_eq_mul_inv,show (0.0000625:ℝ)⁻¹ = 16000 by norm_num] at b
  linarith only [b,h]

/-- The accumulated error still tends to zero at this stopping time. -/
theorem steps_error :
    Tendsto (fun n : ℕ => (steps n : ℝ) * (n:ℝ)^(-0.00025:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.00025)).const_mul_left
    (8000001:ℝ)
  have b : Tendsto (fun n : ℕ => 8000001 * log n / (n:ℝ)^(0.00025:ℝ)) atTop (𝓝 0) :=
    h.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' ?_ ?_ b
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_steps] with n hn
  rw [rpow_neg (Nat.cast_nonneg n),← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hn (by positivity)

/-- If each step loses more than the target amount of information,
the initial log budget is exhausted before the last step. -/
theorem info_time :
    ∀ᶠ n : ℕ in atTop, ∀ A I : ℕ → ℝ,
      (∀ t, 0 ≤ A t) → A 0 ≤ log n →
      (∀ t, A (t+1) ≤ A t - 0.0000625 * I t + (n:ℝ)^(-0.00025:ℝ)) →
      ∃ t < steps n, I t ≤ 1/200 := by
  have e := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.00025)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    (tendsto_order.mp e).2 (0.0000625/1000) (by norm_num)] with n h small A I pos init rec
  change 1 ≤ log (n:ℝ) at h
  change (n:ℝ)^(-0.00025:ℝ) < 0.0000625/1000 at small
  by_contra! bad
  have loss (k : ℕ) (hk : k ≤ steps n) : A k + k * (0.0000625/250:ℝ) ≤ A 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lt := Nat.lt_of_succ_le hk
      push_cast
      linarith only [rec k,bad k lt,small,ih lt.le]
  have bound : 500 * log n / 0.0000625 ≤ (steps n:ℝ) := Nat.le_ceil _
  rw [div_eq_mul_inv,show (0.0000625:ℝ)⁻¹ = 16000 by norm_num] at bound
  linarith only [bound,loss (steps n) le_rfl,pos (steps n),init,h]

end
end FourierDim.Info
