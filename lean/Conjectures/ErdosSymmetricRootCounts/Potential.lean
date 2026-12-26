import Conjectures.ErdosSymmetricRootCounts.Construct
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The logarithmic potential behind the examples above the Chebyshev density

The Poisson integral used for the balayage onto `[b,1]`, and the elementary primitive which
evaluates the potential deficit.
-/

namespace ErdosSymmetricRootCounts

open Real MeasureTheory Metric

/-! ### The Poisson kernel on the upper half circle -/

/-- The Poisson kernel of the disk at the point `-ρ`. -/
noncomputable def pois (ρ φ : ℝ) : ℝ := (1 - ρ ^ 2) / (1 + 2 * ρ * cos φ + ρ ^ 2)

lemma pois_den_pos {ρ : ℝ} (hρ : |ρ| < 1) (φ : ℝ) : 0 < 1 + 2 * ρ * cos φ + ρ ^ 2 := by
  have h1 : |ρ * cos φ| ≤ |ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have h2 := (neg_abs_le (ρ * cos φ)).trans' (neg_le_neg h1)
  have h3 : 0 < (1 - |ρ|) ^ 2 := by
    have : 0 < 1 - |ρ| := by linarith
    positivity
  rw [sub_sq, sq_abs] at h3
  linarith

lemma continuous_pois {ρ : ℝ} (hρ : |ρ| < 1) : Continuous (pois ρ) :=
  Continuous.div continuous_const (by fun_prop) fun φ => (pois_den_pos hρ φ).ne'

lemma pois_nonneg {ρ : ℝ} (hρ : |ρ| < 1) (φ : ℝ) : 0 ≤ pois ρ φ := by
  refine div_nonneg ?_ (pois_den_pos hρ φ).le
  have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
  linarith

lemma poissonKernel_neg {ρ φ : ℝ} :
    poissonKernel 0 (-ρ : ℂ) (circleMap 0 1 φ) = pois ρ φ := by
  rw [poissonKernel_def]
  simp only [sub_zero, norm_circleMap_zero, abs_one, one_pow, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, pois]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, sub_neg_eq_add, Complex.add_re,
    Complex.add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero]
  linear_combination sin_sq_add_cos_sq φ

/-- The Poisson formula for a function analytic in a neighbourhood of the closed disk. -/
lemma integral_pois_mul_re {ρ : ℝ} (hρ : |ρ| < 1) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (hc : Continuous fun φ => f (circleMap 0 1 φ)) :
    ∫ φ in (0 : ℝ)..2 * π, pois ρ φ * (f (circleMap 0 1 φ)).re = 2 * π * (f (-ρ)).re := by
  have hw : (-ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_neg, Complex.norm_real]
  have h := hf.circleAverage_poissonKernel_smul (c := 0) (R := 1) hw
  rw [circleAverage_def] at h
  have hint : IntervalIntegrable (fun φ => (pois ρ φ : ℂ) * f (circleMap 0 1 φ)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp (continuous_pois hρ)).mul hc) _ _
  have e : ∫ φ in (0 : ℝ)..2 * π, (poissonKernel 0 (-ρ : ℂ) • f) (circleMap 0 1 φ) =
      ∫ φ in (0 : ℝ)..2 * π, (pois ρ φ : ℂ) * f (circleMap 0 1 φ) := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    change poissonKernel 0 (-ρ : ℂ) (circleMap 0 1 φ) • f (circleMap 0 1 φ) = _
    rw [poissonKernel_neg, Complex.real_smul]
  rw [e] at h
  have h2 := congrArg Complex.re h
  rw [Complex.smul_re, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint] at h2
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, smul_eq_mul] at h2
  rw [← h2]
  field_simp

lemma integral_pois {ρ : ℝ} (hρ : |ρ| < 1) : ∫ φ in (0 : ℝ)..π, pois ρ φ = π := by
  have h := integral_pois_mul_re hρ (f := fun _ => 1) (diffContOnCl_const) continuous_const
  simp only [Complex.one_re, mul_one] at h
  have h2 : ∫ φ in π..2 * π, pois ρ φ = ∫ φ in (0 : ℝ)..π, pois ρ φ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (pois ρ) (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    unfold pois
    rw [cos_two_pi_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    ((continuous_pois hρ).intervalIntegrable _ _)
    ((continuous_pois hρ).intervalIntegrable _ _), h2] at h
  linarith

/-- The balayage identity: the Poisson integral of `log |1 + σ e^{±iφ}|`. -/
lemma integral_pois_log {ρ : ℝ} (hρ : |ρ| < 1) {σ : ℂ} (hσ : ‖σ‖ < 1) :
    ∫ φ in (0 : ℝ)..π, pois ρ φ *
      (Real.log ‖1 + σ * circleMap 0 1 φ‖ + Real.log ‖1 + σ * circleMap 0 1 (-φ)‖) =
      2 * π * Real.log ‖1 - σ * ρ‖ := by
  have hslit : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + σ * z ∈ Complex.slitPlane := by
    intro z hz
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hσ
  set f : ℂ → ℂ := fun z => Complex.log (1 + σ * z) with hf
  have hfd : DiffContOnCl ℂ f (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
    exact (DifferentiableAt.clog (f := fun z => 1 + σ * z) (by fun_prop)
      (hslit z hz)).differentiableWithinAt
  have hfc : Continuous fun φ => f (circleMap 0 1 φ) := by
    refine Continuous.clog (by fun_prop) fun φ => hslit _ ?_
    rw [norm_circleMap_zero, abs_one]
  have h := integral_pois_mul_re hρ hfd hfc
  simp only [hf, Complex.log_re] at h
  have hne : ∀ φ : ℝ, ‖1 + σ * circleMap 0 1 φ‖ ≠ 0 := fun φ =>
    norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero (hslit _ (by rw [norm_circleMap_zero, abs_one])))
  have hcont : Continuous fun φ => pois ρ φ * Real.log ‖1 + σ * circleMap 0 1 φ‖ :=
    (continuous_pois hρ).mul (Continuous.log (by fun_prop) hne)
  have hcont' : Continuous fun φ => pois ρ φ * Real.log ‖1 + σ * circleMap 0 1 (-φ)‖ :=
    (continuous_pois hρ).mul (Continuous.log (by fun_prop) fun φ => hne _)
  have h2 : ∫ φ in π..2 * π, pois ρ φ * Real.log ‖1 + σ * circleMap 0 1 φ‖ =
      ∫ φ in (0 : ℝ)..π, pois ρ φ * Real.log ‖1 + σ * circleMap 0 1 (-φ)‖ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun φ => pois ρ φ * Real.log ‖1 + σ * circleMap 0 1 φ‖) (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have e : circleMap 0 1 (2 * π - φ) = circleMap 0 1 (-φ) := by
      rw [← periodic_circleMap 0 1 (-φ)]
      congr 1
      ring
    change pois ρ (2 * π - φ) * Real.log ‖1 + σ * circleMap 0 1 (2 * π - φ)‖ = _
    rw [e]
    unfold pois
    rw [cos_two_pi_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), h2,
    ← intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
      (hcont'.intervalIntegrable _ _)] at h
  rw [show (1 : ℂ) - σ * ρ = 1 + σ * -ρ by ring, ← h]
  exact intervalIntegral.integral_congr fun φ _ => by ring

/-! ### The primitive -/

/-- The kernel `log |(c_y + c_w)/(c_y - c_w)|`, `c_t = sqrt (1 - t²)`. -/
noncomputable def kern (y w : ℝ) : ℝ :=
  log ((sqrt (1 - y ^ 2) + sqrt (1 - w ^ 2)) / |sqrt (1 - y ^ 2) - sqrt (1 - w ^ 2)|)

/-- The kernel of the derivative of the potential. -/
noncomputable def hfun (W y : ℝ) : ℝ :=
  log ((y * sqrt (1 - W ^ 2) + W * sqrt (1 - y ^ 2)) /
    |y * sqrt (1 - W ^ 2) - W * sqrt (1 - y ^ 2)|)

/-- The continuous form of `W · kern y W - y · hfun W y`. -/
noncomputable def phi (y w : ℝ) : ℝ :=
  2 * w * log (sqrt (1 - y ^ 2) + sqrt (1 - w ^ 2)) -
    2 * y * log (y * sqrt (1 - w ^ 2) + w * sqrt (1 - y ^ 2)) +
    (y - w) * log (y - w) + (y - w) * log (y + w)

lemma sqrt_facts {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < sqrt (1 - t ^ 2) ∧ sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := by
  have h : 0 < 1 - t ^ 2 := by
    have := pow_lt_one₀ ht0 ht1 two_ne_zero
    linarith
  exact ⟨sqrt_pos.2 h, sq_sqrt h.le⟩

lemma kern_eq {y w : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w < 1) (h : y ≠ w) :
    kern y w = 2 * log (sqrt (1 - y ^ 2) + sqrt (1 - w ^ 2)) - log (y - w) - log (y + w) := by
  have hs := sqrt_facts hw0 hw1
  set a := sqrt (1 - y ^ 2) with ha
  set b := sqrt (1 - w ^ 2) with hb
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha2 : a ^ 2 = 1 - y ^ 2 := by
    refine sq_sqrt ?_
    have := pow_le_one₀ hy0 hy1 (n := 2)
    linarith
  have hyw : 0 < y + w := by
    rcases hy0.lt_or_eq with h' | h'
    · linarith
    · have : w ≠ 0 := fun hw => h (by rw [← h', hw])
      have : 0 < w := lt_of_le_of_ne hw0 this.symm
      linarith
  have hab : 0 < a + b := by linarith [hs.1]
  have hprod : (a - b) * (a + b) = -((y - w) * (y + w)) := by
    linear_combination ha2 - hs.2
  have habs : |a - b| = |y - w| * (y + w) / (a + b) := by
    rw [eq_div_iff hab.ne', ← abs_of_pos hab, ← abs_mul, hprod, abs_neg, abs_mul,
      abs_of_pos hyw]
  have hyw' : 0 < |y - w| := abs_pos.2 (sub_ne_zero.2 h)
  have e : (a + b) / |a - b| = (a + b) ^ 2 / (|y - w| * (y + w)) := by
    rw [habs]
    field_simp
  rw [kern, ← ha, ← hb, e, log_div (by positivity) (mul_pos hyw' hyw).ne', log_pow,
    log_mul hyw'.ne' hyw.ne', log_abs]
  push_cast
  ring

lemma hfun_eq {W y : ℝ} (hW0 : 0 < W) (hW1 : W < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h : y ≠ W) :
    hfun W y = 2 * log (y * sqrt (1 - W ^ 2) + W * sqrt (1 - y ^ 2)) - log (y - W) -
      log (y + W) := by
  have hs := sqrt_facts hW0.le hW1
  set q := sqrt (1 - W ^ 2) with hq
  set c := sqrt (1 - y ^ 2) with hc
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - y ^ 2 := by
    refine sq_sqrt ?_
    have := pow_le_one₀ hy0 hy1 (n := 2)
    linarith
  have hyW : 0 < y + W := by linarith
  have hsum : 0 < y * q + W * c := by
    rcases hy0.lt_or_eq with h' | h'
    · have := mul_pos h' hs.1
      have := mul_nonneg hW0.le hc0
      linarith
    · have : c = 1 := by rw [hc, ← h']; simp
      rw [← h', this]
      linarith
  have hprod : (y * q - W * c) * (y * q + W * c) = (y - W) * (y + W) := by
    linear_combination y ^ 2 * hs.2 - W ^ 2 * hc2
  have habs : |y * q - W * c| = |y - W| * (y + W) / (y * q + W * c) := by
    rw [eq_div_iff hsum.ne', ← abs_of_pos hsum, ← abs_mul, hprod, abs_mul, abs_of_pos hyW]
  have hyW' : 0 < |y - W| := abs_pos.2 (sub_ne_zero.2 h)
  have e : (y * q + W * c) / |y * q - W * c| = (y * q + W * c) ^ 2 / (|y - W| * (y + W)) := by
    rw [habs]
    field_simp
  rw [hfun, ← hq, ← hc, e, log_div (by positivity) (mul_pos hyW' hyW).ne', log_pow,
    log_mul hyW'.ne' hyW.ne', log_abs]
  push_cast
  ring

lemma kern_nonneg (y w : ℝ) : 0 ≤ kern y w := by
  have ha := sqrt_nonneg (1 - y ^ 2)
  have hb := sqrt_nonneg (1 - w ^ 2)
  unfold kern
  set a := sqrt (1 - y ^ 2)
  set b := sqrt (1 - w ^ 2)
  rcases eq_or_ne a b with h | h
  · simp [h]
  refine log_nonneg ?_
  rw [one_le_div (abs_pos.2 (sub_ne_zero.2 h))]
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma hfun_nonneg {W y : ℝ} (hW : 0 ≤ W) (hy : 0 ≤ y) : 0 ≤ hfun W y := by
  have ha := mul_nonneg hy (sqrt_nonneg (1 - W ^ 2))
  have hb := mul_nonneg hW (sqrt_nonneg (1 - y ^ 2))
  unfold hfun
  set a := y * sqrt (1 - W ^ 2)
  set b := W * sqrt (1 - y ^ 2)
  rcases eq_or_ne a b with h | h
  · simp [h]
  refine log_nonneg ?_
  rw [one_le_div (abs_pos.2 (sub_ne_zero.2 h))]
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma continuous_sub_mul_log (a : ℝ) : Continuous fun x : ℝ => (a - x) * log (a - x) :=
  continuous_mul_log.comp (continuous_const.sub continuous_id)

lemma hasDerivAt_phi_y {W y : ℝ} (hW0 : 0 < W) (hW1 : W < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (h : y ≠ W) : HasDerivAt (fun y => phi y W) (-hfun W y) y := by
  have hq := sqrt_facts hW0.le hW1
  have hc := sqrt_facts hy0.le hy1
  rw [hfun_eq hW0 hW1 hy0.le hy1.le h]
  unfold phi
  set q := sqrt (1 - W ^ 2) with hqd
  set c := sqrt (1 - y ^ 2) with hcd
  have hsum : 0 < y * q + W * c := add_pos (mul_pos hy0 hq.1) (mul_pos hW0 hc.1)
  have hcq : 0 < c + q := add_pos hc.1 hq.1
  have hyW : y - W ≠ 0 := sub_ne_zero.2 h
  have hyW' : y + W ≠ 0 := (add_pos hy0 hW0).ne'
  have dc : HasDerivAt (fun y => sqrt (1 - y ^ 2)) (-y / c) y := by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    have hpos : 1 - y ^ 2 ≠ 0 := by
      rw [← hc.2]
      exact pow_ne_zero 2 hc.1.ne'
    refine (h1.sqrt hpos).congr_deriv ?_
    rw [← hcd]
    have := hc.1.ne'
    field_simp
  have d1 := ((dc.add_const q).log hcq.ne').const_mul (2 * W)
  have d2 := ((hasDerivAt_id y).const_mul 2).mul
    ((((hasDerivAt_id y).mul_const q).add (dc.const_mul W)).log hsum.ne')
  have d3 := (hasDerivAt_mul_log hyW).comp y ((hasDerivAt_id y).sub_const W)
  have d4 := ((hasDerivAt_id y).sub_const W).mul (((hasDerivAt_id y).add_const W).log hyW')
  refine (((d1.sub d2).add d3).add d4).congr_deriv ?_
  simp only [id_eq, Pi.add_apply, ← hcd]
  have key : -(W * y) / (c * (c + q)) - y * (q * c - W * y) / (c * (y * q + W * c)) +
      y / (y + W) = 0 := by
    have := hc.1.ne'
    field_simp
    linear_combination (W * c * y) * hc.2 - (W * c * y) * hq.2
  have e : (y - W) * (1 / (y + W)) = 2 * y / (y + W) - 1 := by
    field_simp
    ring
  rw [e]
  have e2 : 2 * W * (-y / c / (c + q)) = 2 * (-(W * y) / (c * (c + q))) := by
    have := hc.1.ne'
    field_simp
  have e3 : 2 * y * ((1 * q + W * (-y / c)) / (y * q + W * c)) =
      2 * (y * (q * c - W * y) / (c * (y * q + W * c))) := by
    have := hc.1.ne'
    field_simp
    ring
  rw [e2, e3]
  linear_combination 2 * key

lemma continuousOn_phi_y {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1) :
    ContinuousOn (fun y => phi y W) (Set.Icc 0 1) := by
  have hq := sqrt_facts hW0.le hW1
  unfold phi
  refine ((ContinuousOn.sub ?_ ?_).add ?_).add ?_
  · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun y _ => ?_)
    exact (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hq.1).ne'
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun y hy => ?_)
    rcases hy.1.lt_or_eq with h | h
    · exact (add_pos_of_pos_of_nonneg (mul_pos h hq.1) (mul_nonneg hW0.le (sqrt_nonneg _))).ne'
    · rw [← h]
      simpa using hW0.ne'
  · exact (continuous_mul_log.comp (continuous_id.sub continuous_const)).continuousOn
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun y hy => ?_)
    exact (add_pos_of_nonneg_of_pos hy.1 hW0).ne'

lemma phi_one {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1) : phi 1 W = 0 := by
  have hq := sqrt_facts hW0.le hW1
  unfold phi
  set q := sqrt (1 - W ^ 2) with hqd
  have h1 : sqrt (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
  have h2 : log (1 - W) + log (1 + W) = 2 * log q := by
    rw [← log_mul (by linarith) (by linarith), show (1 - W) * (1 + W) = q ^ 2 by
      rw [hq.2]; ring, log_pow]
    norm_num
  rw [h1, zero_add, mul_zero, add_zero, one_mul]
  linear_combination (1 - W) * h2

/-- `phi (·, W)` decreases from `phi 0 W` to `phi 1 W = 0`. -/
lemma phi_antitoneOn {W : ℝ} (hW0 : 0 < W) (hW1 : W < 1) :
    AntitoneOn (fun y => phi y W) (Set.Icc 0 1) := by
  have piece : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (∀ y ∈ Set.Ioo a b, y ≠ W) →
      AntitoneOn (fun y => phi y W) (Set.Icc a b) := by
    intro a b ha hb hne
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => -hfun W y) (convex_Icc a b)
      ((continuousOn_phi_y hW0 hW1).mono (Set.Icc_subset_Icc ha hb)) (fun y hy => ?_)
      fun y hy => ?_
    · rw [interior_Icc] at hy ⊢
      exact (hasDerivAt_phi_y hW0 hW1 (ha.trans_lt hy.1) (hy.2.trans_le hb)
        (hne y hy)).hasDerivWithinAt
    · rw [interior_Icc] at hy
      exact neg_nonpos.2 (hfun_nonneg hW0.le (ha.trans hy.1.le))
  have h := AntitoneOn.union_right (piece 0 W le_rfl hW1.le fun y hy => hy.2.ne)
    (piece W 1 hW0.le le_rfl fun y hy => hy.1.ne') (isGreatest_Icc hW0.le)
    (isLeast_Icc hW1.le)
  rwa [Set.Icc_union_Icc_eq_Icc hW0.le hW1.le] at h

lemma phi_nonneg {W y : ℝ} (hW0 : 0 < W) (hW1 : W < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ phi y W := by
  have h := phi_antitoneOn hW0 hW1 ⟨hy0, hy1⟩ ⟨zero_le_one, le_rfl⟩ hy1
  have h' : phi 1 W ≤ phi y W := h
  rwa [phi_one hW0 hW1] at h'

lemma hasDerivAt_phi_w {y w : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 < w) (hw1 : w < 1)
    (h : y ≠ w) : HasDerivAt (fun w => phi y w + 2 * sqrt (1 - y ^ 2) * arcsin w) (kern y w) w := by
  have hd := sqrt_facts hw0.le hw1
  rw [kern_eq hy0 hy1 hw0.le hw1 h]
  unfold phi
  set c := sqrt (1 - y ^ 2) with hcd
  set d := sqrt (1 - w ^ 2) with hdd
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - y ^ 2 := by
    refine sq_sqrt ?_
    have := pow_le_one₀ hy0 hy1 (n := 2)
    linarith
  have hcd0 : 0 < c + d := add_pos_of_nonneg_of_pos hc0 hd.1
  have hyw : y - w ≠ 0 := sub_ne_zero.2 h
  have hyw' : y + w ≠ 0 := (add_pos_of_nonneg_of_pos hy0 hw0).ne'
  have hsum : 0 < y * d + w * c := by
    rcases hy0.lt_or_eq with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos h' hd.1) (mul_nonneg hw0.le hc0)
    · have : c = 1 := by rw [hcd, ← h']; simp
      rw [← h', this]
      linarith
  have dd : HasDerivAt (fun w => sqrt (1 - w ^ 2)) (-w / d) w := by
    have h1 : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-(2 * w)) w := by
      simpa using (hasDerivAt_pow 2 w).const_sub 1
    have hpos : 1 - w ^ 2 ≠ 0 := by
      rw [← hd.2]
      exact pow_ne_zero 2 hd.1.ne'
    refine (h1.sqrt hpos).congr_deriv ?_
    rw [← hdd]
    have := hd.1.ne'
    field_simp
  have d1 := ((hasDerivAt_id w).const_mul 2).mul ((dd.const_add c).log hcd0.ne')
  have d2 := (((dd.const_mul y).add ((hasDerivAt_id w).mul_const c)).log hsum.ne').const_mul (2 * y)
  have d3 := (hasDerivAt_mul_log hyw).comp w ((hasDerivAt_id w).const_sub y)
  have d4 := ((hasDerivAt_id w).const_sub y).mul (((hasDerivAt_id w).const_add y).log hyw')
  have d5 := (Real.hasDerivAt_arcsin (by linarith : w ≠ -1) hw1.ne).const_mul (2 * c)
  refine ((((d1.sub d2).add d3).add d4).add d5).congr_deriv ?_
  simp only [id_eq, Pi.add_apply, ← hdd]
  have key : -w ^ 2 / (d * (c + d)) - y * (c * d - y * w) / (d * (y * d + w * c)) -
      w / (y + w) + c / d = 0 := by
    have h1 := hd.1.ne'
    have h2 := hcd0.ne'
    have h3 := hsum.ne'
    have E : -w ^ 2 * (y * d + w * c) * (y + w) - y * (c * d - y * w) * (c + d) * (y + w) -
        w * d * (c + d) * (y * d + w * c) + c * (c + d) * (y * d + w * c) * (y + w) = 0 := by
      linear_combination (w * (c * w + c * y + d * y)) * hc2 -
        (w * (c * w + c * y + d * y)) * hd.2
    have e : -w ^ 2 / (d * (c + d)) - y * (c * d - y * w) / (d * (y * d + w * c)) -
        w / (y + w) + c / d = (-w ^ 2 * (y * d + w * c) * (y + w) -
        y * (c * d - y * w) * (c + d) * (y + w) - w * d * (c + d) * (y * d + w * c) +
        c * (c + d) * (y * d + w * c) * (y + w)) /
        (d * (c + d) * (y * d + w * c) * (y + w)) := by
      generalize y * d + w * c = s at h3 ⊢
      generalize c + d = t at h2 ⊢
      generalize hu : y + w = u
      rw [hu] at hyw'
      field_simp
    rw [e, E, zero_div]
  have e : (y - w) * (1 / (y + w)) = 1 - 2 * w / (y + w) := by
    field_simp
    ring
  rw [e]
  have e2 : 2 * w * (-w / d / (c + d)) = 2 * (-w ^ 2 / (d * (c + d))) := by
    have := hd.1.ne'
    field_simp
  have e3 : 2 * y * ((y * (-w / d) + 1 * c) / (y * d + w * c)) =
      2 * (y * (c * d - y * w) / (d * (y * d + w * c))) := by
    have := hd.1.ne'
    field_simp
    ring
  have e4 : 2 * c * (1 / d) = 2 * (c / d) := by ring
  rw [e2, e3, e4]
  linear_combination 2 * key

lemma continuousOn_phi_w {y W : ℝ} (hy0 : 0 ≤ y) (hW1 : W < 1) :
    ContinuousOn (fun w => phi y w + 2 * sqrt (1 - y ^ 2) * arcsin w) (Set.Icc 0 W) := by
  have hd : ∀ w ∈ Set.Icc (0 : ℝ) W, 0 < sqrt (1 - w ^ 2) := fun w hw =>
    (sqrt_facts hw.1 (hw.2.trans_lt hW1)).1
  unfold phi
  refine (((ContinuousOn.sub ?_ ?_).add ?_).add ?_).add (by fun_prop)
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun w hw => ?_)
    exact (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (hd w hw)).ne'
  · rcases hy0.lt_or_eq with h | h
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun w hw => ?_)
      exact (add_pos_of_pos_of_nonneg (mul_pos h (hd w hw))
        (mul_nonneg hw.1 (sqrt_nonneg _))).ne'
    · rw [← h]
      simp only [mul_zero, zero_mul]
      exact continuousOn_const
  · exact (continuous_sub_mul_log y).continuousOn
  · rcases hy0.lt_or_eq with h | h
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun w hw => ?_)
      exact (add_pos_of_pos_of_nonneg h hw.1).ne'
    · rw [← h]
      simp only [zero_sub, zero_add, neg_mul]
      exact continuous_mul_log.neg.continuousOn

/-- **The primitive** of the kernel. -/
lemma integral_kern {y W : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hW0 : 0 < W) (hW1 : W < 1) :
    IntervalIntegrable (kern y) volume 0 W ∧
      ∫ w in (0 : ℝ)..W, kern y w = phi y W + 2 * sqrt (1 - y ^ 2) * arcsin W := by
  set P : ℝ → ℝ := fun w => phi y w + 2 * sqrt (1 - y ^ 2) * arcsin w with hP
  have piece : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ W → (∀ w ∈ Set.Ioo a b, y ≠ w) →
      IntervalIntegrable (kern y) volume a b ∧ ∫ w in a..b, kern y w = P b - P a := by
    intro a b ha hab hb hne
    have hc : ContinuousOn P (Set.Icc a b) :=
      (continuousOn_phi_w hy0 hW1).mono (Set.Icc_subset_Icc ha hb)
    have hder : ∀ w ∈ Set.Ioo a b, HasDerivAt P (kern y w) w := fun w hw =>
      hasDerivAt_phi_w hy0 hy1 (ha.trans_lt hw.1) ((hw.2.trans_le hb).trans hW1) (hne w hw)
    have hint : IntervalIntegrable (kern y) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact intervalIntegral.integrableOn_deriv_of_nonneg hc hder fun w _ => kern_nonneg _ _
    exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hder hint⟩
  have hP0 : P 0 = 0 := by
    simp only [hP, phi, arcsin_zero, mul_zero, add_zero, zero_mul, sub_zero,
      zero_pow two_ne_zero, sqrt_one, mul_one, zero_sub]
    ring
  rcases lt_or_ge y W with h | h
  · obtain ⟨i1, e1⟩ := piece 0 y le_rfl hy0 h.le fun w hw => hw.2.ne'
    obtain ⟨i2, e2⟩ := piece y W hy0 h.le le_rfl fun w hw => hw.1.ne
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, hP0]
    simp only [hP]
    ring
  · obtain ⟨i1, e1⟩ := piece 0 W le_rfl hW0.le le_rfl fun w hw => (hw.2.trans_le h).ne'
    refine ⟨i1, ?_⟩
    rw [e1, hP0, sub_zero]

end ErdosSymmetricRootCounts
