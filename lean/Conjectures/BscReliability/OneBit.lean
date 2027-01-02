import Conjectures.BscReliability.Consts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The one-bit inequality (1)

For `0 < p < 1/2`, `c = 1/2 - p`, `L = log₂((1-p)/p)`, `q = z/(1+z)`, `λ = c L (1-q)/q` and
`0 ≤ v ≤ 1`, with `r = p + c v` and `B(v) = v²/(4r(1-r)) - v/2`:
`D(r‖p) ≤ E_c + λ B(v)`.
-/

namespace BscReliability

open Real

/-- `λ = c L (1-q)/q`. -/
noncomputable def lam (p : ℝ) : ℝ := (1 / 2 - p) * logb 2 ((1 - p) / p) * (1 - qq p) / qq p

/-- `B(v) = v²/(4r(1-r)) - v/2` with `r = p + (1/2 - p) v`. -/
noncomputable def Bfun (p v : ℝ) : ℝ :=
  v ^ 2 / (4 * (p + (1 / 2 - p) * v) * (1 - (p + (1 / 2 - p) * v))) - v / 2

lemma log_ratio_ge {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    2 * (1 - 2 * t) ≤ log ((1 - t) / t) := by
  set w := 1 - 2 * t with hw
  have hw0 : 0 ≤ w := by linarith
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw0]; linarith
  have hs := hasSum_log_sub_log_of_abs_lt_one hw1
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have e : log ((1 - t) / t) = log (1 + w) - log (1 - w) := by
    rw [← log_div (by linarith) (by linarith)]
    congr 1; rw [hw]; field_simp; ring
  rw [e]
  simpa using h0

lemma klBits_le_chi {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    klBits r t ≤ (r - t) ^ 2 / (t * (1 - t) * log 2) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  unfold klBits logb
  have h1 := log_le_sub_one_of_pos (div_pos hr0 ht0)
  have h2 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - r) (by linarith : 0 < 1 - t))
  have e : (r - t) ^ 2 / (t * (1 - t)) = r * (r / t - 1) + (1 - r) * ((1 - r) / (1 - t) - 1) := by
    field_simp; ring
  have key : r * log (r / t) + (1 - r) * log ((1 - r) / (1 - t)) ≤ (r - t) ^ 2 / (t * (1 - t)) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 hr0.le
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - r)
    linarith
  rw [show (r - t) ^ 2 / (t * (1 - t) * log 2) = (r - t) ^ 2 / (t * (1 - t)) / log 2 by
    rw [div_div]]
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right key hl2.le

lemma rem_identity (t r : ℝ) (ht : 1 - 2 * t ≠ 0) (hr : r ≠ 0) (hr1 : 1 - r ≠ 0) :
    (2 * (r * (t ^ 2 + (1 - t) ^ 2) - t ^ 2) / (1 - 2 * t)) ^ 2 / (4 * r * (1 - r)) -
      2 * (r * (t ^ 2 + (1 - t) ^ 2) - t ^ 2) / (1 - 2 * t) / 2 -
      2 * t * (1 - t) / (2 * (t ^ 2 + (1 - t) ^ 2)) *
        (2 * (r * (t ^ 2 + (1 - t) ^ 2) - t ^ 2) / (1 - 2 * t) - 2 * t * (1 - t)) =
    (r - t) ^ 2 / (1 - 2 * t) ^ 2 * (t ^ 2 / r + (1 - t) ^ 2 / (1 - r)) := by
  have hS : t ^ 2 + (1 - t) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * t - 1)]
  field_simp
  ring

/-- The core inequality, parametrized by `t ∈ (0, 1/2)` with `p = t²/(t²+(1-t)²)`. -/
theorem one_bit_core {t p v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2)
    (hp : p = t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    klBits (p + (1 / 2 - p) * v) p ≤ klBits t p +
      (1 / 2 - p) * logb 2 ((1 - p) / p) * (1 - 2 * t * (1 - t)) / (2 * t * (1 - t)) *
      (v ^ 2 / (4 * (p + (1 / 2 - p) * v) * (1 - (p + (1 / 2 - p) * v))) - v / 2) := by
  set q := 2 * t * (1 - t) with hq
  set s := t ^ 2 + (1 - t) ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have h1q : 1 - q = s := by rw [hq, hs]; ring
  have hq0 : 0 < q := by rw [hq]; nlinarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have h1p : 1 - p = (1 - t) ^ 2 / s := by rw [hp]; field_simp; ring
  have hp12 : p < 1 / 2 := by
    rw [hp, div_lt_iff₀ hs0]; nlinarith
  set c := 1 / 2 - p with hc
  have hc0 : 0 < c := by linarith
  set r := p + c * v with hr
  have hr0 : 0 < r := by rw [hr]; nlinarith
  have hr1 : r < 1 := by rw [hr]; nlinarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h1t : 0 < 1 - t := by linarith
  -- p + c q = t
  have hpt : p + c * q = t := by rw [hc, hq, hp]; field_simp; ring
  -- L = 2 log₂((1-t)/t)
  have hL : logb 2 ((1 - p) / p) = 2 * logb 2 ((1 - t) / t) := by
    have : (1 - p) / p = ((1 - t) / t) ^ 2 := by rw [h1p, hp]; field_simp
    rw [this, logb_pow]; push_cast; ring
  -- decomposition D(r‖p) = D(t‖p) + (L/2)(r-t) + D(r‖t)
  have hdec : klBits r p = klBits t p + logb 2 ((1 - p) / p) / 2 * (r - t) + klBits r t := by
    have e1 : logb 2 (t / p) - logb 2 ((1 - t) / (1 - p)) = logb 2 ((1 - p) / p) / 2 := by
      rw [hL, ← logb_div (div_pos ht0 hp0).ne' (div_pos h1t (by linarith)).ne']
      rw [h1p, hp]; field_simp
    unfold klBits
    rw [show r / p = (r / t) * (t / p) by field_simp,
      show (1 - r) / (1 - p) = ((1 - r) / (1 - t)) * ((1 - t) / (1 - p)) by field_simp,
      logb_mul (div_pos hr0 ht0).ne' (div_pos ht0 hp0).ne',
      logb_mul (div_pos (by linarith : (0:ℝ) < 1 - r) h1t).ne' (div_pos h1t (by linarith)).ne']
    rw [← e1]; ring
  -- remainder identity
  have hrem : v ^ 2 / (4 * r * (1 - r)) - v / 2 - q / (2 * (1 - q)) * (v - q) =
      (r - t) ^ 2 / (1 - 2 * t) ^ 2 * (t ^ 2 / r + (1 - t) ^ 2 / (1 - r)) := by
    have h12 : 1 - 2 * t ≠ 0 := by linarith
    have hr1' : 1 - r ≠ 0 := by linarith
    have hcv : r - t = c * (v - q) := by rw [hr, ← hpt]; ring
    have hc' : c = (1 - 2 * t) / (2 * s) := by rw [hc, hp]; field_simp; ring
    have hr0' : r ≠ 0 := hr0.ne'
    have hv : v = (r - p) / c := by rw [hr]; field_simp; ring
    have hv' : v = 2 * (r * (t ^ 2 + (1 - t) ^ 2) - t ^ 2) / (1 - 2 * t) := by
      rw [hv, hc', hp, hs]; field_simp
    rw [hv', h1q, hq, hs]
    exact rem_identity t r h12 hr0' hr1'
  have hpar : 1 ≤ t ^ 2 / r + (1 - t) ^ 2 / (1 - r) := by
    have hr1' : 0 < 1 - r := by linarith
    have : t ^ 2 / r + (1 - t) ^ 2 / (1 - r) - 1 = (t - r) ^ 2 / (r * (1 - r)) := by
      field_simp; ring
    have : 0 ≤ (t - r) ^ 2 / (r * (1 - r)) := by positivity
    linarith
  -- λ and its comparison
  set lamv := c * logb 2 ((1 - p) / p) * (1 - q) / q with hlamv
  have hlam_eq : lamv = (1 - 2 * t) * log ((1 - t) / t) / (q * log 2) := by
    have hc' : c = (1 - 2 * t) / (2 * s) := by rw [hc, hp]; field_simp; ring
    rw [hlamv, hL, hc', h1q]; unfold logb; field_simp
  have hlog := log_ratio_ge ht0 ht.le
  have hlam_ge : 1 / (t * (1 - t) * log 2) ≤ lamv / (1 - 2 * t) ^ 2 := by
    have h12 : 0 < 1 - 2 * t := by linarith
    have e : lamv / (1 - 2 * t) ^ 2 = log ((1 - t) / t) / (2 * t * (1 - t) * (1 - 2 * t) * log 2) := by
      rw [hlam_eq, hq]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ t * (1 - t) * log 2)
    nlinarith
  have hlam0 : 0 ≤ lamv := by
    rw [hlam_eq]
    have h12 : 0 ≤ 1 - 2 * t := by linarith
    have : 0 ≤ log ((1 - t) / t) := by linarith
    positivity
  have hchi := klBits_le_chi hr0 hr1 ht0 (by linarith)
  -- combine
  have hlin : lamv * (q / (2 * (1 - q)) * (v - q)) = logb 2 ((1 - p) / p) / 2 * (r - t) := by
    have hcv : r - t = c * (v - q) := by rw [hr, ← hpt]; ring
    have h1q' : 1 - q ≠ 0 := by rw [h1q]; exact hs0.ne'
    rw [hcv, hlamv]; field_simp [h1q']
  have hB : v ^ 2 / (4 * r * (1 - r)) - v / 2 =
      q / (2 * (1 - q)) * (v - q) +
        (r - t) ^ 2 / (1 - 2 * t) ^ 2 * (t ^ 2 / r + (1 - t) ^ 2 / (1 - r)) := by
    linarith [hrem]
  have hquad : klBits r t ≤ lamv * ((r - t) ^ 2 / (1 - 2 * t) ^ 2 *
      (t ^ 2 / r + (1 - t) ^ 2 / (1 - r))) := by
    have hsq : 0 ≤ (r - t) ^ 2 := sq_nonneg _
    calc klBits r t ≤ (r - t) ^ 2 / (t * (1 - t) * log 2) := hchi
      _ = (r - t) ^ 2 * (1 / (t * (1 - t) * log 2)) := by ring
      _ ≤ (r - t) ^ 2 * (lamv / (1 - 2 * t) ^ 2) := mul_le_mul_of_nonneg_left hlam_ge hsq
      _ = lamv * ((r - t) ^ 2 / (1 - 2 * t) ^ 2) * 1 := by ring
      _ ≤ lamv * ((r - t) ^ 2 / (1 - 2 * t) ^ 2) * (t ^ 2 / r + (1 - t) ^ 2 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hpar (by positivity)
      _ = _ := by ring
  have hgoal : klBits r p ≤ klBits t p + lamv * (v ^ 2 / (4 * r * (1 - r)) - v / 2) := by
    rw [hdec, hB, mul_add, hlin]
    linarith
  have e4 : 4 * (p + (1 / 2 - p) * v) * (1 - (p + (1 / 2 - p) * v)) = 4 * r * (1 - r) := by
    rw [hr, hc]
  rw [e4]
  convert hgoal using 2

lemma p_eq_tt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p = tt p ^ 2 / (tt p ^ 2 + (1 - tt p) ^ 2) := by
  have a : 0 < sqrt p := sqrt_pos.2 hp0
  have b : 0 < sqrt (1 - p) := sqrt_pos.2 (by linarith)
  have ha : sqrt p ^ 2 = p := sq_sqrt hp0.le
  have hb' : sqrt (1 - p) ^ 2 = 1 - p := sq_sqrt (by linarith)
  have hs : sqrt p + sqrt (1 - p) ≠ 0 := by linarith
  have h1t : 1 - tt p = sqrt (1 - p) / (sqrt p + sqrt (1 - p)) := by
    unfold tt; field_simp; ring
  rw [h1t]; unfold tt
  rw [div_pow, div_pow, ← add_div, div_div_div_cancel_right₀ (pow_ne_zero 2 hs), ha, hb']
  field_simp; ring

lemma tt_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : tt p < 1 / 2 := by
  have a : 0 < sqrt p := sqrt_pos.2 hp0
  have hlt : sqrt p < sqrt (1 - p) := sqrt_lt_sqrt hp0.le (by linarith)
  unfold tt
  rw [div_lt_iff₀ (by linarith)]; linarith

/-- **Inequality (1)**: `D(r‖p) ≤ E_c + λ B(v)` for `0 < p < 1/2`, `0 ≤ v ≤ 1`,
`r = p + (1/2 - p) v`. -/
theorem one_bit {p v : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    klBits (p + (1 / 2 - p) * v) p ≤ Ec p + lam p * Bfun p v := by
  have hp1 : p < 1 := by linarith
  have h := one_bit_core (tt_mem hp0 hp1).1 (tt_lt_half hp0 hp) (p_eq_tt hp0 hp1) hv0 hv1
  unfold Ec lam Bfun
  rw [qq_eq hp0 hp1]
  exact h

end BscReliability
