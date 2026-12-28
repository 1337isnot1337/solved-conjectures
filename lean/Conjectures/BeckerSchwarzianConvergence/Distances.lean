import Conjectures.BeckerSchwarzianConvergence.Basic

/-!
# Becker's question: the two weighted distances

The Schwarzian distance of `f_n` and `f` is at most `8π²/n²`, and the lower limit of the
pre-Schwarzian distance is at least `2/π`.
-/

open Filter Topology
open scoped ENNReal

namespace BeckerSchwarzianConvergence

noncomputable section

/-- `S_{f_n} - S_f = -α_n² U'² / 2` in the exterior. -/
theorem schwarzian_approximant_sub (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    schwarzian (approximant n) z - schwarzian limitMap z =
      -(1 / 2) * alpha n ^ 2 * deriv stripMap z ^ 2 := by
  have hD := sq_sub_one_ne hz
  rw [(approximant_derivatives n hz).2, (limitMap_derivatives hz).2, (hasDerivAt_stripMap hz).deriv]
  field_simp
  ring

lemma weight_pos {z : ℂ} (hz : z ∈ exterior) : 0 < ‖z‖ ^ 2 - 1 := by
  have h1 : 1 < ‖z‖ := hz
  nlinarith

/-- `(|z|² - 1) |U'(z)| ≤ 2`. -/
lemma weight_mul_deriv_stripMap_le {z : ℂ} (hz : z ∈ exterior) :
    (‖z‖ ^ 2 - 1) * ‖deriv stripMap z‖ ≤ 2 := by
  have h : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 - 1‖ := by
    have := norm_sub_norm_le (z ^ 2) 1
    rwa [norm_pow, norm_one] at this
  have hpos : 0 < ‖z ^ 2 - 1‖ := norm_pos_iff.mpr (sq_sub_one_ne hz)
  rw [(hasDerivAt_stripMap hz).deriv, norm_div, norm_neg, Complex.norm_two, mul_div_assoc',
    div_le_iff₀ hpos]
  linarith

/-- The pointwise form of the Schwarzian estimate. -/
theorem weighted_schwarzian_le (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    (‖z‖ ^ 2 - 1) ^ 2 * ‖schwarzian (approximant n) z - schwarzian limitMap z‖ ≤
      8 * Real.pi ^ 2 / ((n : ℝ) ^ 2 + 4 * Real.pi ^ 2) := by
  have h := weight_mul_deriv_stripMap_le hz
  have h0 := (weight_pos hz).le
  have hsq : ((‖z‖ ^ 2 - 1) * ‖deriv stripMap z‖) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h0 (norm_nonneg _)) h 2
  have he : 8 * Real.pi ^ 2 / ((n : ℝ) ^ 2 + 4 * Real.pi ^ 2) = 2 * ‖alpha n‖ ^ 2 := by
    rw [norm_alpha_sq]; ring
  have hhalf : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
  rw [he, schwarzian_approximant_sub n hz, norm_mul, norm_mul, norm_pow, norm_pow, hhalf]
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖alpha n‖)]

/-- The Schwarzian distance is at most `8π² / (n² + 4π²)`. -/
theorem schwarzianDist_le (n : ℕ) :
    schwarzianDist (approximant n) limitMap ≤
      ENNReal.ofReal (8 * Real.pi ^ 2 / ((n : ℝ) ^ 2 + 4 * Real.pi ^ 2)) :=
  iSup₂_le fun _ hz => ENNReal.ofReal_le_ofReal (weighted_schwarzian_le n hz)

/-- The Schwarzian distance is at most `8π² / n²` for `n ≥ 1`. -/
theorem schwarzianDist_le' {n : ℕ} (hn : 1 ≤ n) :
    schwarzianDist (approximant n) limitMap ≤ ENNReal.ofReal (8 * Real.pi ^ 2 / (n : ℝ) ^ 2) := by
  refine (schwarzianDist_le n).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pi_pos
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem tendsto_schwarzianDist :
    Tendsto (fun n => schwarzianDist (approximant n) limitMap) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 8 * Real.pi ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using schwarzianDist_le' hn

/-! ### The pre-Schwarzian derivatives -/

/-- The point `x_n = coth (n / 2) = (e^n + 1) / (e^n - 1)`. -/
def testPoint (n : ℕ) : ℝ := (Real.exp n + 1) / (Real.exp n - 1)

lemma one_lt_exp {n : ℕ} (hn : 1 ≤ n) : 1 < Real.exp n :=
  Real.one_lt_exp_iff.mpr (by exact_mod_cast hn)

lemma one_lt_testPoint {n : ℕ} (hn : 1 ≤ n) : 1 < testPoint n := by
  have := one_lt_exp hn
  rw [testPoint, one_lt_div (by linarith)]
  linarith

lemma testPoint_mem {n : ℕ} (hn : 1 ≤ n) : (testPoint n : ℂ) ∈ exterior := by
  change 1 < ‖(testPoint n : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (one_lt_testPoint hn).trans_le (le_abs_self _)

/-- `U(x_n) = n`. -/
lemma stripMap_testPoint {n : ℕ} (hn : 1 ≤ n) : stripMap (testPoint n) = n := by
  have h := one_lt_exp hn
  have e : (testPoint n + 1) / (testPoint n - 1) = Real.exp n := by
    have : Real.exp n - 1 ≠ 0 := by linarith
    have h2 : (Real.exp n + 1) / (Real.exp n - 1) - 1 ≠ 0 := by
      rw [div_sub_one this]
      exact div_ne_zero (by norm_num) this
    rw [testPoint, div_eq_iff h2]
    field_simp
    ring
  have e' : ((testPoint n : ℂ) + 1) / ((testPoint n : ℂ) - 1) = (Real.exp n : ℂ) := by
    rw [← e]; push_cast; rfl
  rw [stripMap, e', ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp

/-- The small parameter `4π² / ω_n`. -/
def delta (n : ℕ) : ℂ := 4 * Real.pi ^ 2 / omega n

lemma delta_ne_zero (n : ℕ) : delta n ≠ 0 :=
  div_ne_zero (by simp) (omega_ne_zero n)

/-- `exp (α_n n) = exp (4π² / ω_n)`. -/
lemma exp_alpha_mul_nat (n : ℕ) : Complex.exp (alpha n * n) = Complex.exp (delta n) := by
  rw [← Complex.exp_periodic (delta n)]
  congr 1
  have h := omega_ne_zero n
  have h2 : (n : ℂ) = omega n - 2 * Real.pi * Complex.I := by simp [omega]
  rw [alpha, delta, div_mul_eq_mul_div, div_add' _ _ _ h, div_left_inj' h, h2]
  linear_combination (-4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq

lemma tendsto_delta : Tendsto delta atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall delta_ne_zero⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ => ‖(4 * Real.pi ^ 2 : ℂ)‖ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [delta, norm_div]
  refine div_le_div_of_nonneg_left (norm_nonneg _) hn' ?_
  have := Complex.abs_re_le_norm (omega n)
  rwa [omega_re, abs_of_pos hn'] at this

/-- The weighted difference of the pre-Schwarzian derivatives at `x_n`. -/
lemma weighted_preSchwarzian_testPoint {n : ℕ} (hn : 1 ≤ n) :
    (‖(testPoint n : ℂ)‖ ^ 2 - 1) *
        ‖preSchwarzian (approximant n) (testPoint n) - preSchwarzian limitMap (testPoint n)‖ =
      ‖Complex.I / Real.pi * ((Complex.exp (delta n) + 1) /
        ((Complex.exp (delta n) - 1) / delta n)) - 4 / n‖ := by
  have hz := testPoint_mem hn
  have hpos := weight_pos hz
  have hw : (((‖(testPoint n : ℂ)‖ ^ 2 - 1 : ℝ)) : ℂ) = (testPoint n : ℂ) ^ 2 - 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast; rfl
  have hD := sq_sub_one_ne hz
  have hE := exp_sub_one_ne (n := n) hz
  rw [stripMap_testPoint hn, exp_alpha_mul_nat] at hE
  have hd := delta_ne_zero n
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp
  have ho := omega_ne_zero n
  have ha : 2 * alpha n = Complex.I / Real.pi * delta n := by
    rw [alpha, delta]; field_simp; ring
  rw [← abs_of_pos hpos, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, hw,
    (approximant_derivatives n hz).1, (limitMap_derivatives hz).1, stripMap_testPoint hn,
    exp_alpha_mul_nat, ha]
  congr 1
  rw [← sub_div, mul_div_cancel₀ _ hD]
  field_simp
  ring

/-- At `x_n` the weighted difference of the pre-Schwarzian derivatives tends to `2/π`. -/
theorem tendsto_weighted_preSchwarzian_testPoint :
    Tendsto (fun n : ℕ => (‖(testPoint n : ℂ)‖ ^ 2 - 1) *
        ‖preSchwarzian (approximant n) (testPoint n) - preSchwarzian limitMap (testPoint n)‖)
      atTop (𝓝 (2 / Real.pi)) := by
  have hslope : Tendsto (fun d : ℂ => (Complex.exp d - 1) / d) (𝓝[≠] 0) (𝓝 1) := by
    have := (Complex.hasDerivAt_exp 0).tendsto_slope
    rw [Complex.exp_zero] at this
    refine this.congr fun d => ?_
    rw [slope_def_field, Complex.exp_zero, sub_zero]
  have hexp : Tendsto (fun d : ℂ => Complex.exp d + 1) (𝓝[≠] 0) (𝓝 (1 + 1)) := by
    have h : Tendsto (fun d : ℂ => Complex.exp d + 1) (𝓝 0) (𝓝 (Complex.exp 0 + 1)) :=
      (Complex.continuous_exp.add continuous_const).tendsto 0
    rw [Complex.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun n : ℕ => (4 : ℂ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have h := (((((hexp.div hslope one_ne_zero).comp tendsto_delta).const_mul
    (Complex.I / Real.pi)).sub h4).norm)
  have hv : ‖Complex.I / (Real.pi : ℂ) * ((1 + 1) / 1) - 0‖ = 2 / Real.pi := by
    rw [sub_zero, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
    ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [weighted_preSchwarzian_testPoint hn]
  rfl

/-- The lower limit of the pre-Schwarzian distance is at least `2/π`. -/
theorem le_liminf_preSchwarzianDist :
    ENNReal.ofReal (2 / Real.pi) ≤
      liminf (fun n => preSchwarzianDist (approximant n) limitMap) atTop := by
  rw [← (ENNReal.tendsto_ofReal tendsto_weighted_preSchwarzian_testPoint).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_iSup₂ (f := fun z (_ : z ∈ exterior) => ENNReal.ofReal ((‖z‖ ^ 2 - 1) *
    ‖preSchwarzian (approximant n) z - preSchwarzian limitMap z‖)) _ (testPoint_mem hn)

theorem not_tendsto_preSchwarzianDist :
    ¬ Tendsto (fun n => preSchwarzianDist (approximant n) limitMap) atTop (𝓝 0) := by
  intro h
  have h1 := le_liminf_preSchwarzianDist
  rw [h.liminf_eq, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
  have : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  linarith

end

end BeckerSchwarzianConvergence
