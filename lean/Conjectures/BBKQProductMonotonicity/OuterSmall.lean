import Conjectures.BBKQProductMonotonicity.OuterLeft

/-!
# The outer arc for very small angles

For `n θ ≤ 0.8` every factor contributes at least `log (1 + κ τ²) / 2` with `τ = θ / s`.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- One factor for a small angle. -/
theorem le_ell_small {s τ r κ v : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hr : 0 < r) (hφ : r * (τ * s) ≤ 0.8334)
    (hv : r * s ≤ v) (hv' : v ≤ 2.1) (hκ : 0 ≤ κ)
    (h : κ * (1 + v ^ 2 / 3 + 4 * v ^ 4 / 45) ≤ 0.7817) :
    1 / 2 * log (1 + κ * τ ^ 2) ≤ ell s (τ * s) r := by
  set φ := r * (τ * s) with hφd
  set u := r * s with hu
  have hu0 : 0 < u := by positivity
  have hφ0 : 0 < φ := by positivity
  have e : φ = u * τ := by rw [hφd, hu]; ring
  have h1 : 0.7817 * φ ^ 2 ≤ sin φ ^ 2 := by
    have h2 := seven_le_sin hφ0.le
    have hp : φ ^ 2 ≤ 0.6946 := by nlinarith
    have h3 : 0.88423 * φ ≤ sin φ := by
      have h4 : 0 ≤ φ ^ 5 * (1 / 120 - φ ^ 2 / 5040) := mul_nonneg (by positivity) (by linarith)
      have h5 : 0 ≤ φ * (0.6946 - φ ^ 2) := mul_nonneg hφ0.le (by linarith)
      nlinarith
    have h6 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [sq_nonneg φ]
  have h2 : sinh u ^ 2 ≤ u ^ 2 * (1 + v ^ 2 / 3 + 4 * v ^ 4 / 45) := by
    refine (sinh_sq_le hu0.le (hv.trans hv')).trans ?_
    gcongr
  have hS := sinh_pos_iff.2 hu0
  have h3 : κ * τ ^ 2 ≤ sin φ ^ 2 / sinh u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc κ * τ ^ 2 * sinh u ^ 2 ≤ κ * τ ^ 2 * (u ^ 2 * (1 + v ^ 2 / 3 + 4 * v ^ 4 / 45)) := by gcongr
      _ = κ * (1 + v ^ 2 / 3 + 4 * v ^ 4 / 45) * φ ^ 2 := by rw [e]; ring
      _ ≤ 0.7817 * φ ^ 2 := by gcongr
      _ ≤ _ := h1
  have := log_le_log (by positivity) (add_le_add_right h3 1)
  rw [ell]
  linarith

/-- The bound for `τ0` implies the bound for all larger `τ`. -/
theorem small_mono {n κ τ0 τ X : ℝ} (hκ : 0 < κ) (hτ0 : 0 < τ0) (h : τ0 ≤ τ)
    (hn : 2 * (1 + κ * τ0 ^ 2) ≤ n * (κ * τ0 ^ 2))
    (hX : X + 2 * log τ0 ≤ n * (1 / 2 * log (1 + κ * τ0 ^ 2))) :
    X + 2 * log τ ≤ n * (1 / 2 * log (1 + κ * τ ^ 2)) := by
  have hτ := hτ0.trans_le h
  set a := κ * τ0 ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set r := (τ / τ0) ^ 2 with hr
  have hr1 : 1 ≤ r := one_le_pow₀ (by rwa [one_le_div hτ0])
  have hr0 : 0 < r := by linarith
  have hn0 : 0 ≤ n := by
    by_contra hh
    nlinarith [not_le.1 hh]
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := r) (show (0 : ℝ) < 1 by norm_num) hr0
    (show 0 ≤ 1 / (1 + a) by positivity) (show 0 ≤ a / (1 + a) by positivity) (by field_simp)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h1
  have e1 : 1 / (1 + a) + a / (1 + a) * r = (1 + κ * τ ^ 2) / (1 + a) := by
    rw [hr, ha]; field_simp
  rw [e1, log_div (by positivity) (by positivity)] at h1
  have e2 : log r = 2 * (log τ - log τ0) := by
    rw [hr, log_pow, log_div hτ.ne' hτ0.ne']; push_cast; ring
  have h2 : 0 ≤ log r := log_nonneg hr1
  have h3 : 2 ≤ n * (a / (1 + a)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  have h4 := mul_le_mul_of_nonneg_right h3 h2
  have h5 := mul_le_mul_of_nonneg_left h1 hn0
  rw [e2] at h4 h5
  nlinarith

/-- The sum over the first `n` factors for `n θ ≤ 0.8`. -/
theorem outer_small {n : ℕ} {s θ κ v τ0 X : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hτ0 : 0 < τ0)
    (hθ : τ0 * s ≤ θ) (hθ' : n * θ ≤ 0.8) (hκ : 0 < κ) (hv : 0.8334 ≤ v * τ0) (hv' : v ≤ 2.1)
    (h : κ * (1 + v ^ 2 / 3 + 4 * v ^ 4 / 45) ≤ 0.7817)
    (hκn : 2 * (1 + κ * τ0 ^ 2) ≤ 36 * (κ * τ0 ^ 2))
    (hX : X + 2 * log τ0 ≤ n * (1 / 2 * log (1 + κ * τ0 ^ 2))) :
    X + 2 * log (θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 < θ := (mul_pos hτ0 hs).trans_le hθ
  set τ := θ / s with hτ
  have hτ1 : τ0 ≤ τ := by rw [hτ, le_div_iff₀ hs]; exact hθ
  have hτs : τ * s = θ := by rw [hτ]; field_simp
  have hτp := hτ0.trans_le hτ1
  refine (small_mono hκ hτ0 hτ1 (hκn.trans (by gcongr)) hX).trans ?_
  have h1 : ∀ i ∈ range n, 1 / 2 * log (1 + κ * τ ^ 2) ≤ ell s θ (zz i) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    have hφ : zz i * (τ * s) ≤ 0.8334 := by
      rw [hτs]
      have : zz i ≤ 1.04168 * n := by rw [zz]; linarith
      calc zz i * θ ≤ 1.04168 * n * θ := by gcongr
        _ ≤ _ := by linarith
    have hh := le_ell_small (v := v) hs hτp (zz_pos i) hφ ?_ hv' hκ.le h
    · rwa [hτs] at hh
    · have h2 : zz i * s * τ ≤ v * τ := by
        have h3 : v * τ0 ≤ v * τ := by
          have : 0 < v := by
            by_contra hh
            nlinarith [not_lt.1 hh]
          gcongr
        calc _ = zz i * (τ * s) := by ring
          _ ≤ _ := hφ.trans (hv.trans h3)
      exact le_of_mul_le_mul_right h2 hτp
  have h2 := sum_le_sum h1
  rwa [sum_const, card_range, nsmul_eq_mul] at h2

end BBKQProductMonotonicity
