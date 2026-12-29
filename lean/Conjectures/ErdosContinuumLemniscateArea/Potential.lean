import Conjectures.ErdosContinuumLemniscateArea.Identity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Smooth logarithmic potentials of analytic functions

For an entire function `q` and a small `ε` we use a smooth substitute for `k log⁺ |q|`. It vanishes
for `|q| ≤ 1` and equals `k log |q|` minus a constant between `0` and `k ε / 2` for
`|q|² ≥ 1 + ε`. Its complex Laplacian is nonnegative and supported on `1 ≤ |q|² ≤ 1 + ε`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {k ε : ℝ} {q : ℂ → ℂ} {z : ℂ}

/-- A smooth function that is `0` for `s ≤ 1` and `1` for `s ≥ 1 + ε`. -/
def ramp (ε s : ℝ) : ℝ := step ((s - 1) / ε)

lemma ramp_nonneg (ε s : ℝ) : 0 ≤ ramp ε s := step_nonneg _

lemma ramp_le_one (ε s : ℝ) : ramp ε s ≤ 1 := step_le_one _

lemma ramp_zero (hε : 0 < ε) {s : ℝ} (hs : s ≤ 1) : ramp ε s = 0 :=
  step_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

lemma ramp_one (hε : 0 < ε) {s : ℝ} (hs : 1 + ε ≤ s) : ramp ε s = 1 :=
  step_one ((one_le_div₀ hε).2 (by linarith))

lemma contDiff_ramp (ε : ℝ) : ContDiff ℝ 2 (ramp ε) :=
  contDiff_step.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma hasDerivAt_ramp (ε s : ℝ) : HasDerivAt (ramp ε) (deriv (ramp ε) s) s :=
  ((contDiff_ramp ε).differentiable (by norm_num) s).hasDerivAt

lemma deriv_ramp (ε s : ℝ) : deriv (ramp ε) s = deriv step ((s - 1) / ε) / ε := by
  have h := (hasDerivAt_step ((s - 1) / ε)).comp s (((hasDerivAt_id s).sub_const 1).div_const ε)
  exact h.deriv.trans (by ring)

lemma deriv_ramp_nonneg (hε : 0 < ε) (s : ℝ) : 0 ≤ deriv (ramp ε) s := by
  rw [deriv_ramp]; exact div_nonneg (deriv_step_nonneg _) hε.le

lemma deriv_ramp_eq_zero (hε : 0 < ε) {s : ℝ} (hs : s ≤ 1 ∨ 1 + ε ≤ s) :
    deriv (ramp ε) s = 0 := by
  rw [deriv_ramp, deriv_step_eq_zero, zero_div]
  rcases hs with hs | hs
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  · exact Or.inr ((one_le_div₀ hε).2 (by linarith))

/-- The derivative of the radial profile. -/
def ell (ε s : ℝ) : ℝ := ramp ε s / (2 * s)

lemma ell_zero (hε : 0 < ε) {s : ℝ} (hs : s ≤ 1) : ell ε s = 0 := by
  rw [ell, ramp_zero hε hs, zero_div]

lemma contDiff_ell (hε : 0 < ε) : ContDiff ℝ 1 (ell ε) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht using ell_zero hε (le_of_lt ht)
  · push Not at hs
    exact ((contDiff_ramp ε).of_le (by norm_num)).contDiffAt.div
      (contDiffAt_const.mul contDiffAt_id) (by simp; linarith)

/-- The radial profile, a smooth substitute for `log⁺ √t`. -/
def prof (ε t : ℝ) : ℝ := ∫ s in (1 : ℝ)..t, ell ε s

lemma hasDerivAt_prof (hε : 0 < ε) (t : ℝ) : HasDerivAt (prof ε) (ell ε t) t :=
  (contDiff_ell hε).continuous.integral_hasStrictDerivAt 1 t |>.hasDerivAt

lemma prof_zero (hε : 0 < ε) {t : ℝ} (ht : t ≤ 1) : prof ε t = 0 := by
  rw [prof, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro s hs
  rw [uIcc_of_ge ht] at hs
  exact ell_zero hε hs.2

lemma ell_nonneg (hε : 0 < ε) (s : ℝ) : 0 ≤ ell ε s := by
  by_cases hs : s ≤ 1
  · rw [ell_zero hε hs]
  · push Not at hs
    exact div_nonneg (ramp_nonneg _ _) (by linarith)

lemma prof_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ prof ε t := by
  by_cases ht : t ≤ 1
  · rw [prof_zero hε ht]
  · push Not at ht
    exact intervalIntegral.integral_nonneg ht.le fun s _ => ell_nonneg hε s

/-- The defect of the profile at infinity. -/
def defect (ε : ℝ) : ℝ := Real.log (1 + ε) / 2 - prof ε (1 + ε)

lemma integral_half_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, 1 / (2 * s) = Real.log b / 2 - Real.log a / 2 := by
  have h : ∀ s : ℝ, 1 / (2 * s) = 1 / 2 * s⁻¹ := fun s => by
    rw [one_div, mul_inv]; ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab),
    Real.log_div (ha.trans_le hab).ne' ha.ne']
  ring

lemma intervalIntegrable_half_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s => 1 / (2 * s)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun s hs => ?_
  rw [uIcc_of_le hab] at hs
  have : (2 : ℝ) * s ≠ 0 := by have := ha.trans_le hs.1; positivity
  exact ((continuous_const.continuousAt).div (by fun_prop) this).continuousWithinAt

lemma prof_le {t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) : prof ε t ≤ Real.log t / 2 := by
  have h := integral_half_inv one_pos ht
  rw [Real.log_one, zero_div, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_mono_on ht
    ((contDiff_ell hε).continuous.intervalIntegrable _ _)
    (intervalIntegrable_half_inv one_pos ht) fun s hs => ?_
  have : 0 < s := by linarith [hs.1]
  exact div_le_div_of_nonneg_right (ramp_le_one _ _) (by positivity)

lemma defect_nonneg (hε : 0 < ε) : 0 ≤ defect ε := sub_nonneg.2 (prof_le hε (by linarith))

lemma defect_le (hε : 0 < ε) : defect ε ≤ ε / 2 := by
  have := prof_nonneg hε (1 + ε)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)
  unfold defect; linarith

lemma prof_eq (hε : 0 < ε) {t : ℝ} (ht : 1 + ε ≤ t) : prof ε t = Real.log t / 2 - defect ε := by
  have hc := (contDiff_ell hε).continuous
  have h1 : prof ε t = prof ε (1 + ε) + ∫ s in (1 + ε)..t, ell ε s :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h2 : ∫ s in (1 + ε)..t, ell ε s = ∫ s in (1 + ε)..t, 1 / (2 * s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [ell, ramp_one hε hs.1]
  rw [h1, h2, integral_half_inv (by linarith) ht, defect]; ring

/-! ### Potentials -/

/-- The smooth substitute for `k log⁺ |q|`. -/
def pot (k ε : ℝ) (q : ℂ → ℂ) (z : ℂ) : ℝ := k * prof ε (‖q z‖ ^ 2)

/-- The holomorphic derivative of the potential. -/
def dpot (k ε : ℝ) (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  (k * ell ε (‖q z‖ ^ 2) : ℝ) * (deriv q z * conj (q z))

/-- One quarter of the Laplacian of the potential. -/
def dens (k ε : ℝ) (q : ℂ → ℂ) (z : ℂ) : ℝ :=
  k / 2 * ‖deriv q z‖ ^ 2 * deriv (ramp ε) (‖q z‖ ^ 2)

lemma hasWirt_pot (hε : 0 < ε) (hq : Differentiable ℂ q) (z : ℂ) :
    HasWirt (fun w => (pot k ε q w : ℂ)) (dpot k ε q z) (conj (dpot k ε q z)) z := by
  have h := ((hq z).hasDerivAt.hasWirt.sq_norm.real_comp
    (hasDerivAt_prof hε (‖q z‖ ^ 2))).const_mul k
  refine (h.congr (Eventually.of_forall fun w => ?_)).congr_vals ?_ ?_
  · simp [pot]
  · simp only [dpot, map_zero]; push_cast; ring
  · simp only [dpot, map_mul, Complex.conj_ofReal, Complex.conj_conj]; push_cast; ring

lemma hasDerivAt_ell (hε : 0 < ε) (s : ℝ) : HasDerivAt (ell ε) (deriv (ell ε) s) s :=
  ((contDiff_ell hε).differentiable (by norm_num) s).hasDerivAt

lemma ell_add (hε : 0 < ε) (s : ℝ) : s * deriv (ell ε) s + ell ε s = deriv (ramp ε) s / 2 := by
  have h1 := (hasDerivAt_id s).mul (hasDerivAt_ell hε s)
  have h2 : (id * ell ε) = fun s => ramp ε s / 2 := by
    funext t
    by_cases ht : t ≤ 1
    · simp [ell_zero hε ht, ramp_zero hε ht]
    · have : t ≠ 0 := by linarith
      simp only [Pi.mul_apply, id, ell]; field_simp
  rw [h2] at h1
  have := h1.unique ((hasDerivAt_ramp ε s).div_const 2)
  simp only [id] at this
  linarith

lemma hasWirt_dpot (hε : 0 < ε) (hq : Differentiable ℂ q) (z : ℂ) :
    ∃ a, HasWirt (dpot k ε q) a (dens k ε q z) z := by
  have hdq : Differentiable ℂ (deriv q) := fun w =>
    ((hq.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt univ_mem
  have h1 := ((hq z).hasDerivAt.hasWirt.sq_norm.real_comp (hasDerivAt_ell hε (‖q z‖ ^ 2))).const_mul k
  have h2 := h1.mul ((hdq z).hasDerivAt.hasWirt.mul (hq z).hasDerivAt.hasWirt.conj)
  refine ⟨_, (h2.congr (Eventually.of_forall fun w => ?_)).congr_vals rfl ?_⟩
  · simp [dpot]
  · have e : ∀ a : ℂ, ((‖a‖ : ℝ) : ℂ) ^ 2 = a * conj a := fun a => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have h3 := congrArg (fun x : ℝ => (x : ℂ)) (ell_add hε (‖q z‖ ^ 2))
    simp only [dens]
    push_cast at h3 ⊢
    rw [e] at h3 ⊢
    rw [show (k : ℂ) / 2 * (deriv q z * conj (deriv q z)) * (deriv (ramp ε) (‖q z‖ ^ 2) : ℝ) =
      k * (deriv q z * conj (deriv q z)) * ((deriv (ramp ε) (‖q z‖ ^ 2) : ℝ) / 2) by ring, ← h3]
    ring

lemma dens_nonneg (hk : 0 ≤ k) (hε : 0 < ε) (z : ℂ) : 0 ≤ dens k ε q z :=
  mul_nonneg (by positivity) (deriv_ramp_nonneg hε _)

lemma pot_nonneg (hk : 0 ≤ k) (hε : 0 < ε) (z : ℂ) : 0 ≤ pot k ε q z :=
  mul_nonneg hk (prof_nonneg hε _)

lemma pot_eq_zero (hε : 0 < ε) (hz : ‖q z‖ ≤ 1) : pot k ε q z = 0 := by
  rw [pot, prof_zero hε (by nlinarith [norm_nonneg (q z)]), mul_zero]

lemma dpot_eq_zero (hε : 0 < ε) (hz : ‖q z‖ ≤ 1) : dpot k ε q z = 0 := by
  rw [dpot, ell_zero hε (by nlinarith [norm_nonneg (q z)])]; simp

lemma dens_eq_zero (hε : 0 < ε) (hz : ‖q z‖ ^ 2 ≤ 1 ∨ 1 + ε ≤ ‖q z‖ ^ 2) :
    dens k ε q z = 0 := by
  rw [dens, deriv_ramp_eq_zero hε hz, mul_zero]

lemma dpot_eq (hz : q z ≠ 0) :
    dpot k ε q z = (ramp ε (‖q z‖ ^ 2) : ℝ) * (k * deriv q z / (2 * q z)) := by
  have h : ((‖q z‖ : ℝ) : ℂ) ^ 2 = q z * conj (q z) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hc : conj (q z) ≠ 0 := by simpa using hz
  rw [dpot, ell]; push_cast; rw [h]; field_simp

lemma pot_le (hk : 0 ≤ k) (hε : 0 < ε) (hz : 1 ≤ ‖q z‖) : pot k ε q z ≤ k * Real.log ‖q z‖ := by
  refine mul_le_mul_of_nonneg_left ((prof_le hε (one_le_pow₀ hz)).trans_eq ?_) hk
  rw [Real.log_pow]; push_cast; ring

lemma pot_eq (hε : 0 < ε) (hz : 1 + ε ≤ ‖q z‖ ^ 2) :
    pot k ε q z = k * Real.log ‖q z‖ - k * defect ε := by
  rw [pot, prof_eq hε hz, Real.log_pow]; push_cast; ring

lemma contDiff_real {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) : ContDiff ℝ n g :=
  hg.contDiff.restrict_scalars ℝ

lemma contDiff_pot (hε : 0 < ε) (hq : Differentiable ℂ q) : ContDiff ℝ 1 (pot k ε q) := by
  have h1 : ContDiff ℝ 1 (prof ε) := contDiff_one_iff_deriv.2
    ⟨fun t => (hasDerivAt_prof hε t).differentiableAt, by
      rw [funext fun t => (hasDerivAt_prof hε t).deriv]; exact (contDiff_ell hε).continuous⟩
  exact contDiff_const.mul (h1.comp ((contDiff_norm_sq ℝ).comp (contDiff_real hq 1)))

lemma contDiff_dpot (hε : 0 < ε) (hq : Differentiable ℂ q) : ContDiff ℝ 1 (dpot k ε q) := by
  have hdq : Differentiable ℂ (deriv q) := fun w =>
    ((hq.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt univ_mem
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_ell hε).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_real hq 1))))).mul
    ((contDiff_real hdq 1).mul (Complex.conjCLE.contDiff.comp (contDiff_real hq 1)))

lemma continuous_dens (hq : Differentiable ℂ q) : Continuous (dens k ε q) := by
  have hdq : Differentiable ℂ (deriv q) := fun w =>
    ((hq.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt univ_mem
  have h1 := (contDiff_ramp ε).continuous_deriv (by norm_num)
  exact (continuous_const.mul (hdq.continuous.norm.pow 2)).mul
    (h1.comp (hq.continuous.norm.pow 2))

end

end ErdosContinuumLemniscateArea
