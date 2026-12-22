import Mathlib
import Definitions.Def_Prove2MeWrightLogConcavityCounterfamily

/-
Adapted from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
file lean/Conjectures/FerreiraSimonWright.lean and the written proof
results/ferreira-simon-wright/PROOF.md (https://github.com/1337isnot1337/solved-conjectures),
curated by OpenAI Codex and Cinna Davis (tracking and review: issue #100). The conjecture is the
unnumbered conjecture of Ferreira and Simon, "On the log-concavity of the Wright function", §6.4. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the source proves only the boundary family (alpha = 1 - t, beta = 0). Its
lemmas (Gamma reflection, the coefficient bound via log-convexity of Gamma, the coefficient limit
via sinc, dominated convergence for the series limit, the midpoint violation) are generalized here
from the slope pair (1, 0) to an arbitrary pair (a, b) with a, b >= 0, i.e. to the parameters
(1 - a t, b t); the coefficient bound is weakened to 2 (a n + b) so that it covers n = 0 (convexity
of Gamma on [1/2, n + 1] and Gamma(1/2) = sqrt(pi) <= 2). New in this file, following the written
proof's Section 3 and its threshold computation: the interior family (a, b) = (3, 1), the
positivity of the threshold expression (written via the same scaled coefficients, with limit
16 - 2*7 = 2 after division by t^2), the bridge to the platform's `density`, `MidpointFailure` and
`thresholdExpression`, and the final `solution`. Source namespace `FerreiraSimonWright` renamed to
`FerreiraSimonWrightSource`; `module`/`public import`/`@[expose]` lines dropped.
-/

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology Nat

namespace FerreiraSimonWrightSource

/-- Scaled coefficient of the Wright series at parameters `(1 - a t, b t)`. -/
def coeff (a b t : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n / ((n.factorial : ℝ) * Real.Gamma (-(n : ℝ) + (a * n + b) * t)) / t

lemma inv_gamma_reflection {z : ℝ} (hz : 0 < 1 - z) :
    (Real.Gamma z)⁻¹ = Real.Gamma (1 - z) * Real.sin (Real.pi * z) / Real.pi := by
  have hg := (Real.Gamma_pos_of_pos hz).ne'
  have h := congrArg (fun x : ℝ => x⁻¹) (Real.Gamma_mul_Gamma_one_sub z)
  rw [mul_inv_rev, inv_div] at h
  calc
    (Real.Gamma z)⁻¹ = Real.Gamma (1 - z) *
        ((Real.Gamma (1 - z))⁻¹ * (Real.Gamma z)⁻¹) := by
      rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul]
    _ = _ := by rw [h]; ring

/-- The admissible range: `0 ≤ (a n + b) t ≤ n + 1/2` for every `n`. -/
lemma arg_bounds {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hab : (a + b) * t ≤ 1 / 2) (n : ℕ) :
    0 ≤ (a * n + b) * t ∧ (a * n + b) * t ≤ (n : ℝ) + 1 / 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hat : a * t ≤ 1 / 2 := by nlinarith [mul_nonneg hb ht]
  have hbt : b * t ≤ 1 / 2 := by nlinarith [mul_nonneg ha ht]
  refine ⟨by positivity, ?_⟩
  have h1 : a * t * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hat hn
  nlinarith

lemma coeff_reflection {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hab : (a + b) * t ≤ 1 / 2) (n : ℕ) :
    coeff a b t n =
      Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) / (n.factorial : ℝ) *
        (Real.sin (Real.pi * ((a * n + b) * t)) / (Real.pi * t)) := by
  obtain ⟨_, hu⟩ := arg_bounds ha hb ht.le hab n
  have hz : 0 < 1 - (-(n : ℝ) + (a * n + b) * t) := by linarith
  have href := inv_gamma_reflection hz
  have harg : 1 - (-(n : ℝ) + (a * n + b) * t) = (n : ℝ) + 1 - (a * n + b) * t := by ring
  have hsin : Real.sin (Real.pi * (-(n : ℝ) + (a * n + b) * t)) =
      (-1 : ℝ) ^ n * Real.sin (Real.pi * ((a * n + b) * t)) := by
    rw [show Real.pi * (-(n : ℝ) + (a * n + b) * t) =
        Real.pi * ((a * n + b) * t) - n * Real.pi by ring, Real.sin_sub_nat_mul_pi]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [harg, hsin] at href
  unfold coeff
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [href]
  calc
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
        (Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) * (n.factorial : ℝ)⁻¹ *
          (Real.sin (Real.pi * ((a * n + b) * t)) * (Real.pi * t)⁻¹)) := by ring
    _ = _ := by rw [hsign, one_mul]; simp only [mul_inv_rev]

lemma gamma_factor_bound {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hab : (a + b) * t ≤ 1 / 2) (n : ℕ) :
    0 < Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) ∧
      Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) ≤ 2 * (n.factorial : ℝ) := by
  obtain ⟨hu0, hu⟩ := arg_bounds ha hb ht hab n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have harg : (1 / 2 : ℝ) ≤ (n : ℝ) + 1 - (a * n + b) * t ∧
      (n : ℝ) + 1 - (a * n + b) * t ≤ (n : ℝ) + 1 := by constructor <;> linarith
  refine ⟨Real.Gamma_pos_of_pos (by linarith), ?_⟩
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc
    (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)
    (by change 0 < (n : ℝ) + 1; positivity) harg
  rw [Real.Gamma_one_half_eq, Real.Gamma_nat_eq_factorial] at h
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpi : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [Real.pi_lt_four]
  refine h.trans (max_le ?_ ?_) <;> linarith

lemma coeff_bound {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hab : (a + b) * t ≤ 1 / 2) (n : ℕ) :
    |coeff a b t n| ≤ 2 * (a * n + b) := by
  rw [coeff_reflection ha hb ht hab]
  obtain ⟨hgpos, hgle⟩ := gamma_factor_bound ha hb ht.le hab n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : 0 ≤ a * n + b := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hrpos : 0 ≤ Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) / n.factorial :=
    le_of_lt (div_pos hgpos hf)
  have hrle : Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) / n.factorial ≤ 2 := by
    rw [div_le_iff₀ hf]; linarith
  have hden : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hs : |Real.sin (Real.pi * ((a * n + b) * t)) / (Real.pi * t)| ≤ a * n + b := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have h := Real.abs_sin_le_abs (x := Real.pi * ((a * n + b) * t))
    rw [abs_of_nonneg (show 0 ≤ Real.pi * ((a * n + b) * t) by positivity)] at h
    nlinarith
  rw [abs_mul, abs_of_nonneg hrpos]
  calc
    _ ≤ 2 * |Real.sin (Real.pi * ((a * n + b) * t)) / (Real.pi * t)| :=
      mul_le_mul_of_nonneg_right hrle (abs_nonneg _)
    _ ≤ _ := by linarith

lemma coeff_sinc {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hab : (a + b) * t ≤ 1 / 2) (n : ℕ) :
    coeff a b t n =
      Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) / (n.factorial : ℝ) *
        ((a * n + b) * Real.sinc (Real.pi * ((a * n + b) * t))) := by
  rw [coeff_reflection ha hb ht hab]
  by_cases hc : a * n + b = 0
  · simp [hc]
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (mul_ne_zero hc ht.ne'))]
  congr 1
  field_simp

/-- Eventually in `𝓝[>] 0`, the range condition holds. -/
lemma eventually_admissible (a b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ (a + b) * t ≤ 1 / 2 := by
  have hc : Tendsto (fun t : ℝ => (a + b) * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (a + b) * t) (𝓝 0) (𝓝 ((a + b) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.1 hc).2 (1 / 2) (by norm_num)] with t ht h
  exact ⟨ht, h.le⟩

lemma coeff_limit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    Tendsto (fun t : ℝ => coeff a b t n) (𝓝[>] 0) (𝓝 (a * n + b)) := by
  have hg : ContinuousAt Real.Gamma ((n : ℝ) + 1) :=
    (Real.differentiableAt_Gamma (fun m hm => by
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
      linarith)).continuousAt
  have hc : ContinuousAt
      (fun t : ℝ => Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) / (n.factorial : ℝ) *
        ((a * n + b) * Real.sinc (Real.pi * ((a * n + b) * t)))) 0 := by
    apply ContinuousAt.mul
    · apply ContinuousAt.div_const
      have hg' : ContinuousAt Real.Gamma ((n : ℝ) + 1 - (a * n + b) * (0 : ℝ)) := by
        simpa using hg
      exact hg'.comp (f := fun t : ℝ => (n : ℝ) + 1 - (a * n + b) * t) (x := 0)
        (by fun_prop)
    · exact continuousAt_const.mul
        (Real.continuous_sinc.continuousAt.comp (by fun_prop))
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hlim : Tendsto
      (fun t : ℝ => Real.Gamma ((n : ℝ) + 1 - (a * n + b) * t) / (n.factorial : ℝ) *
        ((a * n + b) * Real.sinc (Real.pi * ((a * n + b) * t))))
      (𝓝[>] 0) (𝓝 (a * n + b)) := by
    simpa [Real.Gamma_nat_eq_factorial, hf] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [eventually_admissible a b] with t ⟨ht, hab⟩
  exact (coeff_sinc ha hb ht hab n).symm

/-- The (unnormalized) Wright series of the platform density. -/
def series (a b x : ℝ) : ℝ :=
  ∑' n : ℕ, (-x) ^ n / ((n.factorial : ℝ) * Real.Gamma (b - a * n))

lemma series_scaled (a b t x : ℝ) :
    series (1 - a * t) (b * t) x / t = ∑' n : ℕ, coeff a b t n * x ^ n := by
  unfold series
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  unfold coeff
  rw [show b * t - (1 - a * t) * n = -(n : ℝ) + (a * n + b) * t by ring,
    show (-x) ^ n = (-1 : ℝ) ^ n * x ^ n by rw [← mul_pow]; congr 1; ring]
  ring

theorem series_limit {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun t : ℝ => series (1 - a * t) (b * t) x / t)
      (𝓝[>] 0) (𝓝 (a * (x / (1 - x) ^ 2) + b * (1 - x)⁻¹)) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_norm_lt_one hnorm
  have hsum : HasSum (fun n : ℕ => (a * n + b) * x ^ n)
      (a * (x / (1 - x) ^ 2) + b * (1 - x)⁻¹) := by
    have := (h1.mul_left a).add (h2.mul_left b)
    have e : (fun n : ℕ => (a * n + b) * x ^ n) =
        fun n : ℕ => a * ((n : ℝ) * x ^ n) + b * x ^ n := by
      funext n; ring
    rw [e]; exact this
  have hbound : Summable (fun n : ℕ => 2 * ((a * n + b) * x ^ n)) :=
    hsum.summable.mul_left 2
  have h := tendsto_tsum_of_dominated_convergence hbound
    (fun n : ℕ => (coeff_limit ha hb n).mul_const (x ^ n)) ?_
  · simpa only [← series_scaled, hsum.tsum_eq] using h
  · filter_upwards [eventually_admissible a b] with t ⟨ht, hab⟩
    intro n
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx n)]
    have := mul_le_mul_of_nonneg_right (coeff_bound ha hb ht hab n) (pow_nonneg hx n)
    linarith

/-- Strict midpoint failure of the scaled series at `1/4, 1/2, 3/4`, eventually. -/
lemma raw_midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hneg : (a * ((1 / 2) / (1 - 1 / 2) ^ 2) + b * (1 - 1 / 2)⁻¹) ^ 2 -
      (a * ((1 / 4) / (1 - 1 / 4) ^ 2) + b * (1 - 1 / 4)⁻¹) *
      (a * ((3 / 4) / (1 - 3 / 4) ^ 2) + b * (1 - 3 / 4)⁻¹) < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      series (1 - a * t) (b * t) (1 / 2) ^ 2 <
        series (1 - a * t) (b * t) (1 / 4) * series (1 - a * t) (b * t) (3 / 4) := by
  have hq := series_limit (x := 1 / 4) ha hb (by norm_num) (by norm_num)
  have hm := series_limit (x := 1 / 2) ha hb (by norm_num) (by norm_num)
  have hr := series_limit (x := 3 / 4) ha hb (by norm_num) (by norm_num)
  have hdiff := (hm.pow 2).sub (hq.mul hr)
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hdiff).2 0 hneg] with t ht hd
  have ht : 0 < t := ht
  have hi : (series (1 - a * t) (b * t) (1 / 2) / t) ^ 2 <
      (series (1 - a * t) (b * t) (1 / 4) / t) *
        (series (1 - a * t) (b * t) (3 / 4) / t) := by
    linarith
  rw [div_pow, div_mul_div_comm, ← pow_two] at hi
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos ht)).1 hi

/-- Reciprocal Gamma near the pole `-n`, in terms of the scaled coefficient. -/
lemma inv_gamma_eq_coeff {a b t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    (Real.Gamma (-(n : ℝ) + (a * n + b) * t))⁻¹ =
      (-1) ^ n * (n.factorial : ℝ) * t * coeff a b t n := by
  unfold coeff
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  symm
  calc _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) *
        (t * t⁻¹) * (Real.Gamma (-(n : ℝ) + (a * n + b) * t))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hsign, mul_inv_cancel₀ hf, mul_inv_cancel₀ ht]; ring

end FerreiraSimonWrightSource

end

open Prove2MeWrightLogConcavityCounterfamily

open scoped BigOperators

namespace FerreiraSimonWrightSource
open Filter Set
open scoped Topology Nat

lemma density_eq (a b x : ℝ) :
    Prove2MeWrightLogConcavityCounterfamily.density a b x =
      Real.Gamma (a + b) * series a b x := rfl

lemma midpointFailure_of {a b : ℝ} (hg : 0 < Real.Gamma (a + b))
    (h : series a b (1 / 2) ^ 2 < series a b (1 / 4) * series a b (3 / 4)) :
    Prove2MeWrightLogConcavityCounterfamily.MidpointFailure a b := by
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num,
    density_eq, density_eq, density_eq]
  nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos hg)]

lemma threshold_eq {t : ℝ} (ht : t ≠ 0) :
    Prove2MeWrightLogConcavityCounterfamily.thresholdExpression (1 - 3 * t) t =
      t ^ 2 * (coeff 3 1 t 1 ^ 2 - 2 * (coeff 3 1 t 0 * coeff 3 1 t 2)) := by
  unfold Prove2MeWrightLogConcavityCounterfamily.thresholdExpression
  have e1 : t - (1 - 3 * t) = -((1 : ℕ) : ℝ) + (3 * ((1 : ℕ) : ℝ) + 1) * t := by
    push_cast; ring
  have e0 : t = -((0 : ℕ) : ℝ) + (3 * ((0 : ℕ) : ℝ) + 1) * t := by push_cast; ring
  have e2 : t - 2 * (1 - 3 * t) = -((2 : ℕ) : ℝ) + (3 * ((2 : ℕ) : ℝ) + 1) * t := by
    push_cast; ring
  rw [mul_inv, e1, e2, show Real.Gamma t = Real.Gamma (-((0 : ℕ) : ℝ) + (3 * ((0 : ℕ) : ℝ) + 1) * t)
    from congrArg Real.Gamma e0]
  rw [inv_gamma_eq_coeff ht, inv_gamma_eq_coeff ht, inv_gamma_eq_coeff ht]
  simp only [Nat.factorial, Nat.cast_one, Nat.succ_eq_add_one, zero_add,
    Nat.reduceMul]
  ring

lemma threshold_eventually :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < Prove2MeWrightLogConcavityCounterfamily.thresholdExpression (1 - 3 * t) t := by
  have h0 := coeff_limit (a := 3) (b := 1) (by norm_num) (by norm_num) 0
  have h1 := coeff_limit (a := 3) (b := 1) (by norm_num) (by norm_num) 1
  have h2 := coeff_limit (a := 3) (b := 1) (by norm_num) (by norm_num) 2
  have hd := (h1.pow 2).sub ((h0.mul h2).const_mul 2)
  have hpos : (0 : ℝ) < (3 * ((1 : ℕ) : ℝ) + 1) ^ 2 -
      2 * ((3 * ((0 : ℕ) : ℝ) + 1) * (3 * ((2 : ℕ) : ℝ) + 1)) := by norm_num
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hd).1 0 hpos] with t ht hd
  have ht : 0 < t := ht
  rw [threshold_eq ht.ne']
  exact mul_pos (sq_pos_of_pos ht) hd

theorem main_eventually :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Prove2MeWrightLogConcavityCounterfamily.MidpointFailure (1 - t) 0 ∧
      0 < Prove2MeWrightLogConcavityCounterfamily.thresholdExpression (1 - 3 * t) t ∧
      Prove2MeWrightLogConcavityCounterfamily.MidpointFailure (1 - 3 * t) t := by
  have hb := raw_midpoint (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)
  have hi := raw_midpoint (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / 4 := by
    filter_upwards [eventually_admissible 4 0] with t ⟨ht, h⟩
    linarith
  filter_upwards [hb, hi, threshold_eventually, self_mem_nhdsWithin, hsmall]
    with t hb hi hth ht hs
  have ht : 0 < t := ht
  simp only [one_mul, zero_mul] at hb hi
  refine ⟨midpointFailure_of ?_ hb, hth, midpointFailure_of ?_ hi⟩
  · exact Real.Gamma_pos_of_pos (by linarith)
  · exact Real.Gamma_pos_of_pos (by linarith)

end FerreiraSimonWrightSource

theorem solution :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/3 ∧ ∀ t : ℝ, 0 < t → t < e →
      MidpointFailure (1-t) 0 ∧ 0 < thresholdExpression (1-3*t) t ∧
      MidpointFailure (1-3*t) t := by
  obtain ⟨u, hu, hsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset).1 FerreiraSimonWrightSource.main_eventually
  refine ⟨min u (1 / 3), lt_min hu (by norm_num), min_le_right _ _, fun t ht hte => ?_⟩
  exact hsub ⟨ht, lt_of_lt_of_le hte (min_le_left _ _)⟩
