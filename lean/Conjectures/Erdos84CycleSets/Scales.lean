import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# The scales `L = ⌈log₂ n⌉` and `k = ⌈√L⌉`

Powers of `L` are smaller than `2 ^ k`, and all powers of `2 ^ k` are smaller than every positive
power of `n`.
-/

set_option linter.style.header false

open Filter Topology

namespace Erdos84CycleSets

/-- `k = ⌈√⌈log₂ n⌉⌉`. -/
noncomputable def rootLog (n : ℕ) : ℕ := ⌈√(Nat.clog 2 n : ℝ)⌉₊

lemma le_two_pow_clog (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n

lemma tendsto_clog : Tendsto (fun n => Nat.clog 2 n) atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨2 ^ b, fun n hn => ?_⟩
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (hn.trans (le_two_pow_clog n))

lemma tendsto_sqrt_clog : Tendsto (fun n => √(Nat.clog 2 n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_clog)

lemma tendsto_rootLog : Tendsto rootLog atTop atTop := tendsto_nat_ceil_atTop.comp tendsto_sqrt_clog

lemma clog_le_sq (n : ℕ) : Nat.clog 2 n ≤ rootLog n ^ 2 := by
  have h1 : √(Nat.clog 2 n : ℝ) ≤ rootLog n := Nat.le_ceil _
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n))
  have h3 : (Nat.clog 2 n : ℝ) ≤ (rootLog n : ℝ) ^ 2 := by
    rw [← h2]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  exact_mod_cast h3

/-- Every power of `2 ^ k` is eventually below every positive power of `n`. -/
lemma eventually_two_pow_le (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (A * rootLog n) ≤ (n : ℝ) ^ ε := by
  wlog hA : 0 ≤ A generalizing A
  · filter_upwards [this 0 le_rfl] with n hn
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hn
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  filter_upwards [tendsto_sqrt_clog.eventually_ge_atTop ((2 * A + ε) / ε + 1),
    eventually_ge_atTop 2] with n hn hn2
  set u := √(Nat.clog 2 n : ℝ) with hu
  have hu2 : u ^ 2 = Nat.clog 2 n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hu1 : 1 ≤ u := by
    have : 0 ≤ (2 * A + ε) / ε := by positivity
    linarith
  have hk : (rootLog n : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (2 * A + ε) ≤ ε * (u - 1) := by
    have : (2 * A + ε) / ε ≤ u - 1 := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hL1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn2
  have h2 : A * rootLog n ≤ ε * (Nat.clog 2 n - 1 : ℕ) := by
    rw [Nat.cast_sub hL1, ← hu2]
    push_cast
    have h3 : A * rootLog n ≤ A * (u + 1) := by gcongr
    have h4 : (2 * A + ε) * u ≤ ε * (u - 1) * u := by gcongr
    nlinarith
  have h3 : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ n := by
    have := (Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < n)).le
    exact_mod_cast this
  calc (2 : ℝ) ^ (A * rootLog n) ≤ 2 ^ (ε * (Nat.clog 2 n - 1 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    _ = ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ^ ε := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 hε.le

/-- Every power of `L` is eventually below `2 ^ k`. -/
lemma eventually_clog_pow_le (C : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n : ℝ) ^ j ≤ 2 ^ rootLog n := by
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt (2 * j) (r := (2 : ℝ))
    (by norm_num)).comp tendsto_rootLog
  have h2 : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with n hn
  simp only [Function.comp] at hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
  have h3 : (Nat.clog 2 n : ℝ) ^ j ≤ (rootLog n : ℝ) ^ (2 * j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast clog_le_sq n) j
  calc C * (Nat.clog 2 n : ℝ) ^ j ≤ (|C| + 1) * (Nat.clog 2 n : ℝ) ^ j := by
        gcongr; linarith [le_abs_self C]
    _ ≤ (|C| + 1) * (rootLog n : ℝ) ^ (2 * j) := by gcongr
    _ ≤ _ := by rw [mul_comm]; exact hn.le

/-- Every power of `L` is eventually below every positive power of `n`. -/
lemma eventually_clog_pow_le_rpow (C : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n : ℝ) ^ j ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_clog_pow_le C j, eventually_two_pow_le 1 hε] with n h1 h2
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  rw [one_mul, Real.rpow_natCast]

end Erdos84CycleSets
