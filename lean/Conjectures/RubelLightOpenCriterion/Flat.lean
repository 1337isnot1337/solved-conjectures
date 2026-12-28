import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The oscillating flat function
-/

open Filter Topology Polynomial Set
open scoped ContDiff

namespace RubelLightOpenCriterion

/-- The function `φ` with `φ s = exp (-1 / s ^ 2) * sin (1 / s)` for `s ≠ 0` and `φ 0 = 0`. -/
noncomputable def phi (s : ℝ) : ℝ :=
  if s = 0 then 0 else Real.exp (-1 / s ^ 2) * Real.sin (1 / s)

@[simp] lemma phi_zero : phi 0 = 0 := by simp [phi]

/-- The functions `exp (-1 / s ^ 2) * (p (1 / s) * sin (1 / s) + q (1 / s) * cos (1 / s))`. -/
noncomputable def flat (p q : ℝ[X]) (s : ℝ) : ℝ :=
  expNegInvGlue (s ^ 2) * (p.eval s⁻¹ * Real.sin s⁻¹ + q.eval s⁻¹ * Real.cos s⁻¹)

lemma flat_zero (p q : ℝ[X]) : flat p q 0 = 0 := by simp [flat]

lemma phi_eq : phi = flat 1 0 := by
  ext s
  by_cases hs : s = 0
  · simp [hs, flat]
  · have : ¬ s ^ 2 ≤ 0 := not_le.2 (by positivity)
    simp [phi, flat, hs, expNegInvGlue, this, neg_div]

lemma tendsto_glue_mul (p : ℝ[X]) :
    Tendsto (fun s : ℝ ↦ expNegInvGlue (s ^ 2) * p.eval s⁻¹) (𝓝 0) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [mul_add] using hp.add hq
  | monomial n a =>
    have h1 : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    have h2 := ((expNegInvGlue.tendsto_polynomial_inv_mul_zero (1 + X ^ n)).comp h1).const_mul |a|
    rw [mul_zero] at h2
    refine squeeze_zero_norm (fun s ↦ ?_) h2
    have h3 := expNegInvGlue.nonneg (s ^ 2)
    have h4 : |s⁻¹ ^ n| ≤ 1 + (s ^ 2)⁻¹ ^ n := by
      have : (s ^ 2)⁻¹ ^ n = |s⁻¹ ^ n| ^ 2 := by
        rw [sq_abs, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [this]
      nlinarith [sq_nonneg (|s⁻¹ ^ n| - 1), abs_nonneg (s⁻¹ ^ n)]
    simp only [eval_monomial, Real.norm_eq_abs, abs_mul, abs_of_nonneg h3, Function.comp_apply,
      eval_add, eval_one, eval_pow, eval_X]
    calc expNegInvGlue (s ^ 2) * (|a| * |s⁻¹ ^ n|)
        ≤ expNegInvGlue (s ^ 2) * (|a| * (1 + (s ^ 2)⁻¹ ^ n)) := by gcongr
      _ = _ := by ring

lemma tendsto_flat (p q : ℝ[X]) : Tendsto (flat p q) (𝓝 0) (𝓝 0) := by
  have h1 := (tendsto_glue_mul p).abs.add (tendsto_glue_mul q).abs
  simp only [abs_zero, add_zero] at h1
  refine squeeze_zero_norm (fun s ↦ ?_) h1
  rw [flat, mul_add, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← mul_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [← mul_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma hasDerivAt_flat (p q : ℝ[X]) (s : ℝ) :
    HasDerivAt (flat p q) (flat (-X ^ 2 * (derivative p - 2 * X * p - q))
      (-X ^ 2 * (derivative q - 2 * X * q + p)) s) s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [flat_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_flat (X * p) (X * q)).mono_left inf_le_left).congr fun s ↦ ?_
    simp [slope_def_field, flat]
    ring
  · have h1 : flat p q =ᶠ[𝓝 s] fun s ↦ Real.exp (-(s⁻¹) ^ 2) *
        (p.eval s⁻¹ * Real.sin s⁻¹ + q.eval s⁻¹ * Real.cos s⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht
      have ht' : ¬ t ^ 2 ≤ 0 := not_le.2 (by have : t ≠ 0 := ht; positivity)
      simp [flat, expNegInvGlue, ht', inv_pow]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    have ha : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) *
        (p.eval t * Real.sin t + q.eval t * Real.cos t))
        (Real.exp (-(s⁻¹) ^ 2) * (-(2 * s⁻¹)) *
            (p.eval s⁻¹ * Real.sin s⁻¹ + q.eval s⁻¹ * Real.cos s⁻¹) +
          Real.exp (-(s⁻¹) ^ 2) * (((derivative p).eval s⁻¹ * Real.sin s⁻¹ +
            p.eval s⁻¹ * Real.cos s⁻¹) +
            ((derivative q).eval s⁻¹ * Real.cos s⁻¹ + q.eval s⁻¹ * (-Real.sin s⁻¹)))) s⁻¹ := by
      have e1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * s⁻¹)) s⁻¹ := by
        simpa using (hasDerivAt_pow 2 s⁻¹).fun_neg
      exact e1.exp.mul (((p.hasDerivAt _).mul (Real.hasDerivAt_sin _)).add
        ((q.hasDerivAt _).mul (Real.hasDerivAt_cos _)))
    have hb := ha.comp s (hasDerivAt_inv hs)
    refine hb.congr_deriv ?_
    have hs' : ¬ s ^ 2 ≤ 0 := not_le.2 (by positivity)
    simp only [flat, expNegInvGlue, hs', ite_false, eval_mul, eval_neg, eval_pow, eval_X, eval_sub,
      eval_add, eval_ofNat, inv_pow]
    ring

lemma contDiff_flat {n : ℕ∞} (p q : ℝ[X]) : ContDiff ℝ n (flat p q) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing p q with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_flat p q s).continuousAt)
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun s ↦ (hasDerivAt_flat p q s).differentiableAt, by simp, ?_⟩
    rw [funext fun s ↦ (hasDerivAt_flat p q s).deriv]
    exact ihm _ _

theorem contDiff_phi : ContDiff ℝ ∞ phi := by
  rw [phi_eq]; exact contDiff_flat _ _

/-- There are local maxima of `φ` with positive values arbitrarily close to `0`. -/
lemma exists_localMax {ε : ℝ} (hε : 0 < ε) : ∃ s, 0 < s ∧ s < ε ∧ 0 < phi s ∧ IsLocalMax phi s := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := (by positivity : 0 < 1 / ε).trans hk
  have hπ := Real.pi_gt_three
  let a : ℝ := 1 / ((2 * k + 1) * Real.pi)
  let b : ℝ := 1 / ((2 * k) * Real.pi)
  let c : ℝ := 1 / ((2 * k + 1 / 2) * Real.pi)
  have ha0 : 0 < a := by positivity
  have hac : a < c := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hcb : c < b := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hbε : b < ε := by
    refine (one_div_lt_one_div_of_lt (by positivity : 0 < 1 / ε) (hk.trans ?_)).trans_eq
      (one_div_one_div ε)
    nlinarith
  have hval : ∀ t : ℝ, 0 < t → phi (1 / t) = Real.exp (-1 / (1 / t) ^ 2) * Real.sin t := by
    intro t ht
    rw [phi, ite_eq_right (by positivity), one_div_one_div]
  have hpa : phi a = 0 := by
    rw [hval _ (by positivity)]
    have : Real.sin ((2 * k + 1) * Real.pi) = 0 := by
      have := Real.sin_nat_mul_pi (2 * k + 1)
      exact_mod_cast this
    rw [this, mul_zero]
  have hpb : phi b = 0 := by
    rw [hval _ (by positivity)]
    have : Real.sin ((2 * k) * Real.pi) = 0 := by
      have := Real.sin_nat_mul_pi (2 * k)
      exact_mod_cast this
    rw [this, mul_zero]
  have hpc : 0 < phi c := by
    rw [hval _ (by positivity)]
    have : Real.sin ((2 * k + 1 / 2) * Real.pi) = 1 := by
      rw [show (2 * (k : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + k * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [this, mul_one]
    exact Real.exp_pos _
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hac.trans hcb).le)
    contDiff_phi.continuous.continuousOn
  have hps : 0 < phi s := hpc.trans_le (hmax ⟨hac.le, hcb.le⟩)
  have hsa : s ≠ a := by rintro rfl; exact hps.ne' hpa
  have hsb : s ≠ b := by rintro rfl; exact hps.ne' hpb
  have h1 : a < s := lt_of_le_of_ne hs.1 hsa.symm
  have h2 : s < b := lt_of_le_of_ne hs.2 hsb
  exact ⟨s, ha0.trans h1, h2.trans hbε, hps, hmax.isLocalMax (Icc_mem_nhds h1 h2)⟩

end RubelLightOpenCriterion
