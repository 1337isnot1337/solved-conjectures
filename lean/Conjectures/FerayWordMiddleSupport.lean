import Conjectures.FerayWordSupportCount

/-! The exponential support bound turns the Féray dimension cutoff
into a uniform polylogarithmic bound on the number of marked letters. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- For a middle degree the marked set has size at most sixteen times
the square of the binary logarithm. -/
theorem middle_support_le (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : i ∈ middleModes n) :
    (supportSize i : ℝ) ≤ 16 * (Real.logb 2 n)^2 := by
  have hp : 0 < (n : ℝ) := by positivity
  have h := (Finset.mem_filter.mp hi).2.2
  let k := (supportSize i + 1) / 2
  have he : ((2 : ℝ)^k) < largeCutoff n := lt_of_le_of_lt
    (by exact_mod_cast support_exponential_bound i : (2 : ℝ)^k ≤ Module.finrank ℂ i.rep) h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) he.le
  have htwo : Real.logb 2 2 = 1 := by rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have hl : 1 ≤ Real.logb 2 n := by
    rw [← htwo]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  rw [Real.logb_pow, htwo, mul_one, largeCutoff, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hp, Real.logb_pow, Nat.cast_ofNat] at hlog
  have hk : (supportSize i : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show supportSize i ≤ 2 * k by unfold k; omega)
  nlinarith

private theorem eventually_log_power (K : ℝ) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (Real.log n)^p ≤ n := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_loglog_ratio_le |Real.log K|
      (by positivity : (0 : ℝ) < 1 / ((p : ℝ)+1)),
    hl.eventually_ge_atTop 1, eventually_ge_atTop 2] with n h hn hn'
  change 1 ≤ Real.log n at hn
  have hp : 0 < Real.log n := zero_lt_one.trans_le hn
  rw [div_le_iff₀ hp, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hK.ne' (by positivity), Real.log_pow]
  linarith [Real.log_nonneg hn, le_abs_self (Real.log K),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (abs_nonneg (Real.log K))]

theorem eventually_middle_polynomial (K : ℝ) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ middleModes n,
      K * ((supportSize i : ℝ) + 8 * Real.logb 2 n + 1)^p ≤ n := by
  let c := 25 / (Real.log 2)^2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_log_power (K * c ^ p) (by positivity) (2 * p),
      eventually_ge_atTop 2] with n h hn
  intro i hi
  have htwo : Real.logb 2 2 = 1 := by rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have hl : 1 ≤ Real.logb 2 n := by
    rw [← htwo]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have he : c * (Real.log n)^2 = 25 * (Real.logb 2 n)^2 := by
    unfold c
    rw [Real.logb, div_pow]
    ring
  have hx : (supportSize i : ℝ) + 8 * Real.logb 2 n + 1 ≤ c * (Real.log n)^2 := by
    rw [he]
    nlinarith [middle_support_le hn hi]
  rw [pow_mul, mul_assoc, ← mul_pow] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx p) hK.le).trans h


end
end FerayConjugatePowerWord.Mixture
