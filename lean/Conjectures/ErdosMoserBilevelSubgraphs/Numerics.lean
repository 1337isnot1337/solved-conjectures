import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary estimates

The inequality `z² e^{-z} ≤ 4/e²`, the growth facts used for large `h`, and the two
averaging estimates of Section 5.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter

/-- The maximum of `z² e^{-z}`. -/
noncomputable def alpha : ℝ := 4 * exp (-2)

/-- The leading constant `e/√2`. -/
noncomputable def cst : ℝ := exp 1 / √2

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity

theorem cst_pos : 0 < cst := by unfold cst; positivity

theorem alpha_mul_cst_sq : alpha * cst ^ 2 = 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : exp (-2) * exp 1 ^ 2 = 1 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  unfold alpha cst
  rw [div_pow, h2]
  linear_combination 2 * h1

theorem alpha_bounds : 1 / 2 ≤ alpha ∧ alpha ≤ 11 / 20 := by
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h3 : exp (-2) = (exp 1 ^ 2)⁻¹ := by
    rw [← exp_nat_mul, ← Real.exp_neg]; norm_num
  have h4 : (271 / 100 : ℝ) ^ 2 ≤ exp 1 ^ 2 := by gcongr; linarith
  have h5 : exp 1 ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := by gcongr; linarith
  unfold alpha
  rw [h3, ← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem cst_bounds : 1 ≤ cst ∧ cst ≤ 2 := by
  have h := alpha_mul_cst_sq
  have ha := alpha_bounds
  have hc := cst_pos
  constructor
  · nlinarith [sq_nonneg cst]
  · nlinarith [sq_nonneg cst]

theorem sq_mul_exp_neg_le {z : ℝ} (hz : 0 ≤ z) : z ^ 2 * exp (-z) ≤ alpha := by
  have h1 : z / 2 ≤ exp (z / 2 - 1) := by
    have := add_one_le_exp (z / 2 - 1); linarith
  have h2 : (z / 2) ^ 2 ≤ exp (z / 2 - 1) ^ 2 := by gcongr
  have h3 : exp (z / 2 - 1) ^ 2 * exp (-z) = exp (-2) := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have h4 := mul_le_mul_of_nonneg_right h2 (exp_pos (-z)).le
  rw [h3] at h4
  unfold alpha
  nlinarith

theorem exp_neg_le_alpha_div {z : ℝ} (hz : 0 < z) : exp (-z) ≤ alpha / z ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact sq_mul_exp_neg_le hz.le

theorem exp_neg_le_nine {z : ℝ} (hz : 9 ≤ z) : exp (-z) ≤ 81 * exp (-9) / z ^ 2 := by
  have h1 : z / 9 ≤ exp ((z - 9) / 2) := by
    have := add_one_le_exp ((z - 9) / 2); linarith
  have h2 : (z / 9) ^ 2 ≤ exp ((z - 9) / 2) ^ 2 := by gcongr
  have h3 : exp ((z - 9) / 2) ^ 2 * exp (-z) = exp (-9) := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have h4 := mul_le_mul_of_nonneg_right h2 (exp_pos (-z)).le
  rw [h3] at h4
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem eventually_log_le (K : ℝ) : ∀ᶠ h : ℝ in atTop, K * log h ≤ h := by
  have := (isLittleO_log_id_atTop.const_mul_left K).bound (c := 1) one_pos
  filter_upwards [this, eventually_ge_atTop 0] with h hh h0
  have := (le_abs_self _).trans hh
  simpa [abs_of_nonneg h0] using this

theorem eventually_pow_le_exp (K : ℝ) (n : ℕ) : ∀ᶠ h : ℝ in atTop, K * h ^ n ≤ exp h := by
  have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul K
  rw [mul_zero] at this
  filter_upwards [this.eventually_le_const one_pos] with h hh
  rw [exp_neg] at hh
  have := mul_le_mul_of_nonneg_right hh (exp_pos h).le
  rw [one_mul] at this
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- The bound `2 / (1 - e^{-λ})` for a two-sided geometric sum. -/
theorem sum_exp_dist_le {l : ℝ} (hl : 0 < l) (I : Finset ℕ) (j : ℕ) :
    ∑ i ∈ I, exp (-l * |(i : ℝ) - j|) ≤ 2 / (1 - exp (-l)) := by
  have hq0 : 0 ≤ exp (-l) := (exp_pos _).le
  have hq1 : exp (-l) < 1 := exp_lt_one_iff.2 (by linarith)
  have hgeo : ∀ (J : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f J →
      ∑ i ∈ J, exp (-l) ^ f i ≤ (1 - exp (-l))⁻¹ := by
    intro J f hf
    rw [← sum_image (g := f) (f := fun z => exp (-l) ^ z) hf, ← tsum_geometric_of_lt_one hq0 hq1]
    exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun _ _ => by positivity)
  have hterm : ∀ (i z : ℕ), |(i : ℝ) - j| = z → exp (-l * |(i : ℝ) - j|) = exp (-l) ^ z := by
    intro i z h
    rw [h, ← exp_nat_mul]; congr 1; ring
  rw [← sum_filter_add_sum_filter_not I (fun i => i ≤ j), two_mul_inv_eq]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_))
      (hgeo _ (fun i => j - i) ?_)
    · have h := (mem_filter.1 hi).2
      refine hterm i _ ?_
      rw [abs_sub_comm, Nat.cast_sub h, abs_of_nonneg]
      simpa using h
    · intro a ha b hb hab
      have h1 := (mem_filter.1 ha).2
      have h2 := (mem_filter.1 hb).2
      simp only at hab
      omega
  · refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_))
      (hgeo _ (fun i => i - j) ?_)
    · have h : j ≤ i := by have := (mem_filter.1 hi).2; omega
      refine hterm i _ ?_
      rw [Nat.cast_sub h, abs_of_nonneg]
      simpa using h
    · intro a ha b hb hab
      have h1 := (mem_filter.1 ha).2
      have h2 := (mem_filter.1 hb).2
      simp only at hab
      omega
where
  two_mul_inv_eq : 2 / (1 - exp (-l)) = (1 - exp (-l))⁻¹ + (1 - exp (-l))⁻¹ := by ring

/-- Concavity of the logarithm, in the form used to average `ℓ`. -/
theorem sum_mul_log_le {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (w u : ι → ℝ)
    (hw : ∀ i ∈ I, 0 < w i) (hu : ∀ i ∈ I, 0 < u i) {M : ℝ} (hM : ∑ i ∈ I, u i ≤ M) :
    ∑ i ∈ I, w i * log ((∑ i ∈ I, w i) * u i / w i)
      ≤ (∑ i ∈ I, w i) * log M := by
  set W := ∑ i ∈ I, w i with hW
  set Z := ∑ i ∈ I, u i with hZ
  have hW0 : 0 < W := sum_pos hw hI
  have hZ0 : 0 < Z := sum_pos hu hI
  have h1 : ∀ i ∈ I, w i * log (W * u i / w i) ≤ w i * log Z + (W * u i / Z - w i) := by
    intro i hi
    have hwi := hw i hi
    have hui := hu i hi
    have h2 : log (W * u i / w i) = log Z + log (W * u i / (w i * Z)) := by
      rw [← log_mul hZ0.ne' (by positivity)]
      congr 1
      field_simp
    have h3 := log_le_sub_one_of_pos (x := W * u i / (w i * Z)) (by positivity)
    rw [h2, mul_add]
    have h4 := mul_le_mul_of_nonneg_left h3 hwi.le
    have h5 : w i * (W * u i / (w i * Z) - 1) = W * u i / Z - w i := by
      field_simp
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← hW, sum_sub_distrib, ← hW]
  have h6 : ∑ i ∈ I, W * u i / Z = W := by
    rw [← sum_div, ← mul_sum, ← hZ, mul_div_assoc, div_self hZ0.ne', mul_one]
  rw [h6, sub_self, add_zero]
  exact mul_le_mul_of_nonneg_left (log_le_log hZ0 hM) hW0.le

end ErdosMoserBilevelSubgraphs
