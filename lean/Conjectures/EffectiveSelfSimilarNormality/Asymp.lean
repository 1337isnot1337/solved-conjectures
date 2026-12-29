import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Elementary comparisons for large `N`
-/

open Filter Topology

namespace EffectiveSelfSimilarNormality

lemma tendsto_natCast_rpow {s : ℝ} (hs : 0 < s) : Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
  (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

/-- A power times a stretched exponential tends to zero. -/
lemma tendsto_pow_mul_exp (a : ℝ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ a * Real.exp (-c * (N : ℝ) ^ s)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / s) c hc).comp (tendsto_natCast_rpow hs)
  refine h.congr fun N => ?_
  simp only [Function.comp]
  rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ hs.ne']

lemma eventually_pow_mul_exp_le (a : ℝ) {c s ε : ℝ} (hc : 0 < c) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ a * Real.exp (-c * (N : ℝ) ^ s) ≤ ε :=
  (tendsto_pow_mul_exp a hc hs).eventually (ge_mem_nhds hε)

lemma eventually_rpow_le {s ε : ℝ} (hs : s < 0) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ s ≤ ε := by
  have h := (tendsto_rpow_neg_atTop (y := -s) (by linarith)).comp tendsto_natCast_atTop_atTop
  simp only [neg_neg] at h
  exact h.eventually (ge_mem_nhds hε)

lemma eventually_le_rpow {s : ℝ} (hs : 0 < s) (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ s :=
  (tendsto_natCast_rpow hs).eventually_ge_atTop C

lemma eventually_le_loglog (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ Real.log (Real.log N) :=
  ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- Rounding the exponent up costs at most one factor. -/
lemma pow_ceil_logb_bounds {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) :
    x ≤ b ^ ⌈Real.logb b x⌉₊ ∧ b ^ ⌈Real.logb b x⌉₊ ≤ b * x := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have h0 : 0 ≤ Real.logb b x := Real.logb_nonneg hb hx
  rw [← Real.rpow_natCast]
  constructor
  · conv_lhs => rw [← Real.rpow_logb hb0 hb.ne' hx0]
    exact Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
  · calc _ ≤ b ^ (1 + Real.logb b x) := Real.rpow_le_rpow_of_exponent_le hb.le
          (by linarith [Nat.ceil_lt_add_one h0])
      _ = _ := by rw [Real.rpow_add hb0, Real.rpow_one, Real.rpow_logb hb0 hb.ne' hx0]

end EffectiveSelfSimilarNormality
