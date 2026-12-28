import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The potential of the arcsine mixture

`arc x t` is the value at `x ≥ 0` of the logarithmic potential of the arcsine measure on `[0, t]`.
Its average against `ρ * t ^ (ρ - 1) dt` over `[0, b]` is evaluated in closed form by one
primitive. The comparison of `pot` with `2 * x ^ ρ` and the value of the exponent `A` follow from
that closed form.
-/

namespace ErdosReddyReciprocal

open Real MeasureTheory Set Filter
open scoped Topology Interval

/-- The unnormalized density of the beta distribution with parameters `ρ, 1 / 2`. -/
noncomputable def betaWeight (ρ t : ℝ) : ℝ := t ^ (ρ - 1) / √(1 - t)

/-- The incomplete beta integral. -/
noncomputable def beta (ρ v : ℝ) : ℝ := ∫ t in (0 : ℝ)..v, betaWeight ρ t

variable {ρ : ℝ}

lemma betaWeight_pos {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : 0 < betaWeight ρ t :=
  div_pos (rpow_pos_of_pos h.1 _) (sqrt_pos.2 (by linarith [h.2]))

lemma intervalIntegrable_betaWeight (hρ : 0 < ρ) :
    IntervalIntegrable (betaWeight ρ) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := (ρ : ℂ)) (v := ((1 / 2 : ℝ) : ℂ))
    (by simpa using hρ) (by rw [Complex.ofReal_re]; norm_num)).norm
  refine h.congr_ae ?_
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
  have h1 : (0 : ℝ) < 1 - t := by linarith [ht.2]
  have e1 : (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (((1 / 2 : ℝ) : ℂ)) - 1 = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  have e3 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  simp only
  rw [e1, e2, e3, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    Complex.norm_cpow_eq_rpow_re_of_pos h1, Complex.ofReal_re, Complex.ofReal_re, betaWeight,
    rpow_neg h1.le, ← sqrt_eq_rpow, div_eq_mul_inv]

lemma continuousOn_beta (hρ : 0 < ρ) : ContinuousOn (beta ρ) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_betaWeight hρ) (left_mem_uIcc)
  rwa [uIcc_of_le zero_le_one] at this

lemma continuousAt_betaWeight {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt (betaWeight ρ) t := by
  refine ContinuousAt.div (continuousAt_id.rpow_const (Or.inl h.1.ne')) ?_ ?_
  · exact (continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
  · exact (sqrt_pos.2 (by linarith [h.2])).ne'

lemma hasDerivAt_beta (hρ : 0 < ρ) {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (beta ρ) (betaWeight ρ t) t := by
  refine intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_betaWeight hρ).mono_set ?_) ?_ (continuousAt_betaWeight h)
  · rw [uIcc_of_le h.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right h.2.le
  · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx => continuousAt_betaWeight hx) t h

lemma beta_zero : beta ρ 0 = 0 := intervalIntegral.integral_same

lemma strictMonoOn_beta (hρ : 0 < ρ) : StrictMonoOn (beta ρ) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_beta hρ) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_beta hρ ht).deriv]; exact betaWeight_pos ht

lemma beta_one_pos (hρ : 0 < ρ) : 0 < beta ρ 1 := by
  have := strictMonoOn_beta hρ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  rwa [beta_zero] at this

/-! ### The logarithm that evaluates the exponent -/

/-- The primitive `∫_v^1 dt / (t √(1 - t))`. -/
noncomputable def ell (v : ℝ) : ℝ := log ((1 + √(1 - v)) / (1 - √(1 - v)))

lemma sqrt_one_sub_lt {v : ℝ} (hv : 0 < v) : √(1 - v) < 1 := by
  rw [sqrt_lt' one_pos]; linarith

lemma ell_one : ell 1 = 0 := by simp [ell]

lemma continuousOn_ell : ContinuousOn ell (Ioi 0) := by
  have h : Continuous fun v : ℝ => √(1 - v) :=
    continuous_sqrt.comp (continuous_const.sub continuous_id)
  refine ContinuousOn.log ((continuous_const.add h).continuousOn.div
    (continuous_const.sub h).continuousOn fun v hv => ?_) fun v hv => ?_
  · linarith [sqrt_one_sub_lt hv]
  · have := sqrt_one_sub_lt hv
    have := sqrt_nonneg (1 - v)
    exact (div_pos (by linarith) (by linarith)).ne'

lemma hasDerivAt_ell {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt ell (-(1 / (v * √(1 - v)))) v := by
  have h1 : 0 < 1 - v := by linarith [h.2]
  have hr : 0 < √(1 - v) := sqrt_pos.2 h1
  have hr1 := sqrt_one_sub_lt h.1
  have hsq : √(1 - v) ^ 2 = 1 - v := sq_sqrt h1.le
  have hd : HasDerivAt (fun v : ℝ => √(1 - v)) (-1 / (2 * √(1 - v))) v :=
    ((hasDerivAt_id v).const_sub 1).sqrt h1.ne'
  have h2 : 1 - √(1 - v) ≠ 0 := by linarith
  have h3 : 1 + √(1 - v) ≠ 0 := by linarith
  have := ((hd.const_add 1).div (hd.const_sub 1) h2).log (div_ne_zero h3 h2)
  refine HasDerivAt.congr_deriv (f := ell) this ?_
  simp only [Pi.div_apply]
  have hv : v = 1 - √(1 - v) ^ 2 := by linarith
  have hv' : v = (1 - √(1 - v)) * (1 + √(1 - v)) := by linear_combination hv
  have hv0 := h.1.ne'
  generalize √(1 - v) = r at *
  subst hv'
  field_simp
  ring

/-- `ℓ(v)` exceeds the beta mass of `(v, 1)`. -/
lemma beta_sub_lt_ell (hρ : 0 < ρ) {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) :
    beta ρ 1 - beta ρ v < ell v := by
  have hsub : Icc v 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left h.1.le
  have hanti : StrictAntiOn (fun t => ell t + beta ρ t) (Icc v 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc v 1)
      ((continuousOn_ell.mono fun t ht => h.1.trans_le ht.1).add
        ((continuousOn_beta hρ).mono hsub)) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h.1.trans ht.1, ht.2⟩
    have hd : HasDerivAt (fun t => ell t + beta ρ t) _ t :=
      (hasDerivAt_ell ht').add (hasDerivAt_beta hρ ht')
    rw [hd.deriv]
    have h1 : 0 < √(1 - t) := sqrt_pos.2 (by linarith [ht.2])
    have h2 : t ^ ρ < 1 := rpow_lt_one ht'.1.le ht'.2 hρ
    have h3 : betaWeight ρ t = t ^ ρ * (1 / (t * √(1 - t))) := by
      rw [betaWeight, rpow_sub_one ht'.1.ne']; field_simp
    have h4 : 0 < 1 / (t * √(1 - t)) := one_div_pos.2 (mul_pos ht'.1 h1)
    rw [h3]; nlinarith
  have := hanti (left_mem_Icc.2 h.2.le) (right_mem_Icc.2 h.2.le) h.2
  simp only [ell_one] at this
  linarith

lemma ell_le (hρ : 0 < ρ) {v : ℝ} (h : v ∈ Ioo (0 : ℝ) 1) :
    ell v ≤ (v ^ ρ)⁻¹ * (beta ρ 1 - beta ρ v) := by
  have hsub : Icc v 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left h.1.le
  have hv := rpow_pos_of_pos h.1 ρ
  have hmono : MonotoneOn (fun t => ell t + (v ^ ρ)⁻¹ * beta ρ t) (Icc v 1) := by
    have hd : ∀ t ∈ Ioo v 1, HasDerivAt (fun t => ell t + (v ^ ρ)⁻¹ * beta ρ t)
        (-(1 / (t * √(1 - t))) + (v ^ ρ)⁻¹ * betaWeight ρ t) t := fun t ht =>
      (hasDerivAt_ell ⟨h.1.trans ht.1, ht.2⟩).add
        ((hasDerivAt_beta hρ ⟨h.1.trans ht.1, ht.2⟩).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc v 1)
      ((continuousOn_ell.mono fun t ht => h.1.trans_le ht.1).add
        (((continuousOn_beta hρ).mono hsub).const_smul (v ^ ρ)⁻¹)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h.1.trans ht.1, ht.2⟩
      rw [(hd t ht).deriv]
      have h1 : 0 < √(1 - t) := sqrt_pos.2 (by linarith [ht.2])
      have h2 : 1 ≤ (v ^ ρ)⁻¹ * t ^ ρ := by
        rw [inv_mul_eq_div, one_le_div hv]
        exact rpow_le_rpow h.1.le ht.1.le hρ.le
      have h3 : betaWeight ρ t = t ^ ρ * (1 / (t * √(1 - t))) := by
        rw [betaWeight, rpow_sub_one ht'.1.ne']; field_simp
      have h4 : 0 < 1 / (t * √(1 - t)) := one_div_pos.2 (mul_pos ht'.1 h1)
      rw [h3]; nlinarith
  have := hmono (left_mem_Icc.2 h.2.le) (right_mem_Icc.2 h.2.le) h.2.le
  simp only [ell_one] at this
  linarith

/-! ### The averaged arcsine potential -/

/-- The logarithmic potential at `x` of the arcsine measure on `[0, t]`, for `x ≥ 0` and `t > 0`. -/
noncomputable def arc (x t : ℝ) : ℝ := 2 * log ((√(max x t) + √(x - t)) / 2)

lemma arc_of_le {x t : ℝ} (ht : 0 ≤ t) (h : x ≤ t) : arc x t = log (t / 4) := by
  have h4 : t / 4 = (√t / 2) ^ 2 := by rw [div_pow, sq_sqrt ht]; norm_num
  rw [arc, max_eq_right h, sqrt_eq_zero_of_nonpos (sub_nonpos.2 h), add_zero, h4, log_pow]
  norm_num

lemma arc_of_ge {x t : ℝ} (h : t ≤ x) : arc x t = 2 * log ((√x + √(x - t)) / 2) := by
  rw [arc, max_eq_left h]

lemma continuous_arc_arg {x : ℝ} : Continuous fun t : ℝ => (√(max x t) + √(x - t)) / 2 := by
  fun_prop

lemma continuousOn_arc {x : ℝ} (hx : 0 < x) (s : Set ℝ) : ContinuousOn (arc x) s := by
  refine ContinuousOn.mul continuousOn_const (continuous_arc_arg.continuousOn.log fun t _ => ?_)
  have : 0 < √(max x t) := sqrt_pos.2 (lt_max_of_lt_left hx)
  have := sqrt_nonneg (x - t)
  positivity

/-- The closed form of the averaged potential, before normalization. -/
noncomputable def prim (ρ x v : ℝ) : ℝ :=
  v ^ ρ * arc x v - v ^ ρ / ρ + x ^ ρ * beta ρ (min 1 (v / x))

lemma hasDerivAt_prim (hρ : 0 < ρ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hxt : t ≠ x) :
    HasDerivAt (prim ρ x) (ρ * t ^ (ρ - 1) * arc x t) t := by
  have hp : HasDerivAt (fun v : ℝ => v ^ ρ) (ρ * t ^ (ρ - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  have htρ : t ^ ρ = t ^ (ρ - 1) * t := by rw [rpow_sub_one ht.ne']; field_simp
  rcases hxt.lt_or_gt with h | h
  · have hx0 : 0 < x := ht.trans h
    have hq : 0 < √(x - t) := sqrt_pos.2 (by linarith)
    have hP : 0 < √x := sqrt_pos.2 hx0
    have hd : HasDerivAt (fun v : ℝ => √(x - v)) (-1 / (2 * √(x - t))) t :=
      ((hasDerivAt_id t).const_sub x).sqrt (by simp only [id]; linarith)
    have ha : HasDerivAt (arc x)
        (2 * (-1 / (2 * √(x - t)) / 2 / ((√x + √(x - t)) / 2))) t := by
      have := (((hd.const_add √x).div_const 2).log (by positivity)).const_mul 2
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with v hv using arc_of_ge (le_of_lt hv)
    have hv : t / x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht hx0, (div_lt_one hx0).2 h⟩
    have hb : HasDerivAt (fun v => beta ρ (min 1 (v / x))) (betaWeight ρ (t / x) * (1 / x)) t := by
      have := (hasDerivAt_beta hρ hv).comp t ((hasDerivAt_id t).div_const x)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with v hv
      have : v / x ≤ 1 := (div_le_one hx0).2 (le_of_lt hv)
      simp [min_eq_right this]
    have := ((hp.mul ha).sub (hp.div_const ρ)).add (hb.const_mul (x ^ ρ))
    refine HasDerivAt.congr_deriv (f := prim ρ x) this ?_
    have e1 : x ^ ρ * (betaWeight ρ (t / x) * (1 / x)) = t ^ (ρ - 1) * (√x / √(x - t)) := by
      have : 1 - t / x = (x - t) / x := by field_simp
      rw [betaWeight, div_rpow ht.le hx0.le, this, sqrt_div (by linarith), rpow_sub_one hx0.ne']
      have := (rpow_pos_of_pos hx0 ρ).ne'
      field_simp
    have e2 : t = √x ^ 2 - √(x - t) ^ 2 := by
      rw [sq_sqrt hx0.le, sq_sqrt (by linarith)]; ring
    rw [e1, htρ]
    generalize t ^ (ρ - 1) = k
    generalize arc x t = a
    generalize √x = P at *
    generalize √(x - t) = q at *
    have : P + q ≠ 0 := by positivity
    rw [e2]
    field_simp
    ring
  · have ha : HasDerivAt (arc x) (1 / 4 / (t / 4)) t := by
      have := ((hasDerivAt_id t).div_const 4).log (by simp only [id]; positivity)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with v hv
      exact arc_of_le (hx.trans (le_of_lt hv)) (le_of_lt hv)
    have hb : HasDerivAt (fun v => x ^ ρ * beta ρ (min 1 (v / x))) 0 t := by
      refine (hasDerivAt_const t (x ^ ρ * beta ρ 1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with v hv
      rcases hx.eq_or_lt with h0 | h0
      · simp [← h0, zero_rpow hρ.ne']
      · rw [min_eq_left ((one_le_div h0).2 (le_of_lt hv))]
    have := ((hp.mul ha).sub (hp.div_const ρ)).add hb
    refine HasDerivAt.congr_deriv (f := prim ρ x) this ?_
    rw [htρ]
    field_simp
    ring

lemma continuous_rpow_mul_log (hρ : 0 < ρ) : ContinuousOn (fun v : ℝ => v ^ ρ * log v) (Ici 0) := by
  have h : ContinuousOn (fun v : ℝ => ρ⁻¹ * (v ^ ρ * log (v ^ ρ))) (Ici 0) :=
    continuousOn_const.mul (continuous_mul_log.comp_continuousOn
      (continuous_id.rpow_const fun _ => Or.inr hρ.le).continuousOn)
  refine h.congr fun v hv => ?_
  rcases (mem_Ici.1 hv).eq_or_lt with h0 | h0
  · simp [← h0, zero_rpow hρ.ne']
  · simp only; rw [log_rpow h0]; field_simp

lemma continuousOn_prim (hρ : 0 < ρ) {x b : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (prim ρ x) (Icc 0 b) := by
  have hp : ContinuousOn (fun v : ℝ => v ^ ρ) (Icc 0 b) :=
    (continuous_id.rpow_const fun _ => Or.inr hρ.le).continuousOn
  have h1 : ContinuousOn (fun v => v ^ ρ * arc x v) (Icc 0 b) := by
    rcases hx.eq_or_lt with h0 | h0
    · have : ContinuousOn (fun v : ℝ => v ^ ρ * log v - v ^ ρ * log 4) (Icc 0 b) :=
        ((continuous_rpow_mul_log hρ).mono fun v hv => hv.1).sub (hp.mul continuousOn_const)
      refine this.congr fun v hv => ?_
      rcases hv.1.eq_or_lt with h1 | h1
      · simp [← h1, zero_rpow hρ.ne']
      · simp only
        rw [← h0, arc_of_le hv.1 hv.1, log_div h1.ne' (by norm_num)]; ring
    · exact hp.mul (continuousOn_arc h0 _)
  refine (h1.sub (hp.div_const ρ)).add (continuousOn_const.mul ?_)
  refine (continuousOn_beta hρ).comp
    (continuous_const.min (continuous_id.div_const x)).continuousOn fun v hv => ?_
  exact ⟨le_min zero_le_one (div_nonneg hv.1 hx), min_le_left _ _⟩

lemma prim_zero (hρ : 0 < ρ) {x : ℝ} : prim ρ x 0 = 0 := by
  simp [prim, zero_rpow hρ.ne', beta_zero]

lemma intervalIntegrable_arc (hρ : 0 < ρ) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    IntervalIntegrable (fun t => ρ * t ^ (ρ - 1) * arc x t) volume 0 b := by
  have h1 : IntervalIntegrable (fun t : ℝ => ρ * t ^ (ρ - 1)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ρ
  rcases hx.eq_or_lt with h0 | h0
  · subst h0
    have hd : ∀ t ∈ Ioo (min 0 b) (max 0 b), HasDerivAt
        (fun v => log (b / 4) * v ^ ρ - prim ρ 0 v)
        (log (b / 4) * (ρ * t ^ (ρ - 1)) - ρ * t ^ (ρ - 1) * arc 0 t) t := by
      intro t ht
      rw [min_eq_left hb.le, max_eq_right hb.le] at ht
      exact ((hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul _).sub
        (hasDerivAt_prim hρ le_rfl ht.1 ht.1.ne')
    have h2 := intervalIntegral.intervalIntegrable_deriv_of_nonneg ?_ hd ?_
    · have := (h1.const_mul (log (b / 4))).sub h2
      refine this.congr_ae (Eventually.of_forall fun t => ?_)
      simp only; ring
    · rw [uIcc_of_le hb.le]
      exact (continuousOn_const.mul (continuous_id.rpow_const
        fun _ => Or.inr hρ.le).continuousOn).sub (continuousOn_prim hρ le_rfl)
    · intro t ht
      rw [min_eq_left hb.le, max_eq_right hb.le] at ht
      have h3 : arc 0 t ≤ log (b / 4) := by
        rw [arc_of_le ht.1.le ht.1.le]
        exact log_le_log (by linarith [ht.1]) (by linarith [ht.2])
      have h4 : 0 < ρ * t ^ (ρ - 1) := mul_pos hρ (rpow_pos_of_pos ht.1 _)
      nlinarith
  · exact h1.mul_continuousOn (continuousOn_arc h0 _)

lemma integral_arc (hρ : 0 < ρ) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..b, ρ * t ^ (ρ - 1) * arc x t = prim ρ x b := by
  have := integral_eq_of_hasDerivAt_off_countable_of_le (prim ρ x)
    (fun t => ρ * t ^ (ρ - 1) * arc x t) hb.le (countable_singleton x)
    (continuousOn_prim hρ hx)
    (fun t ht => hasDerivAt_prim hρ hx ht.1.1 ht.2) (intervalIntegrable_arc hρ hx hb)
  rw [this, prim_zero hρ, sub_zero]

/-! ### Normalization and the comparison with `2 * x ^ ρ` -/

/-- The right end of the support, `b ^ ρ = B / 2`. -/
noncomputable def edge (ρ : ℝ) : ℝ := (beta ρ 1 / 2) ^ ρ⁻¹

lemma edge_pos (hρ : 0 < ρ) : 0 < edge ρ :=
  rpow_pos_of_pos (half_pos (beta_one_pos hρ)) _

lemma edge_rpow (hρ : 0 < ρ) : edge ρ ^ ρ = beta ρ 1 / 2 :=
  rpow_inv_rpow (half_pos (beta_one_pos hρ)).le hρ.ne'

/-- The potential of the arcsine mixture on `[0, ∞)`. -/
noncomputable def pot (ρ x : ℝ) : ℝ := (edge ρ ^ ρ)⁻¹ * prim ρ x (edge ρ)

/-- The value of `pot - 2 * x ^ ρ` on the support. -/
noncomputable def level (ρ : ℝ) : ℝ := log (edge ρ / 4) - 1 / ρ

lemma pot_of_le (hρ : 0 < ρ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ edge ρ) :
    pot ρ x = level ρ + 2 * x ^ ρ := by
  have hb := edge_pos hρ
  have hB := beta_one_pos hρ
  have h1 : x ^ ρ * beta ρ (min 1 (edge ρ / x)) = x ^ ρ * beta ρ 1 := by
    rcases hx.eq_or_lt with h0 | h0
    · simp [← h0, zero_rpow hρ.ne']
    · rw [min_eq_left ((one_le_div h0).2 h)]
  rw [pot, prim, h1, arc_of_le hb.le h, edge_rpow hρ, level]
  field_simp

lemma pot_of_ge (hρ : 0 < ρ) {x : ℝ} (h : edge ρ ≤ x) :
    pot ρ x = level ρ + ell (edge ρ / x)
      + ((edge ρ / x) ^ ρ)⁻¹ * beta ρ (edge ρ / x) := by
  have hb := edge_pos hρ
  have hx : 0 < x := hb.trans_le h
  have hv0 : 0 < edge ρ / x := div_pos hb hx
  have hv1 : edge ρ / x ≤ 1 := (div_le_one hx).2 h
  have hbρ := rpow_pos_of_pos hb ρ
  have key : arc x (edge ρ) = log (edge ρ / 4) + ell (edge ρ / x) := by
    have hP : 0 < √x := sqrt_pos.2 hx
    have e1 : √(x - edge ρ) = √x * √(1 - edge ρ / x) := by
      rw [← sqrt_mul hx.le]; congr 1; field_simp
    have hr := sqrt_one_sub_lt hv0
    have hr0 := sqrt_nonneg (1 - edge ρ / x)
    have e3 : √(1 - edge ρ / x) ^ 2 = 1 - edge ρ / x := sq_sqrt (by linarith)
    have e4 : edge ρ = √x ^ 2 * (1 - √(1 - edge ρ / x) ^ 2) := by
      rw [e3, sq_sqrt hx.le]; field_simp; ring
    have e5 : edge ρ / 4 = √x ^ 2 * (1 - √(1 - edge ρ / x) ^ 2) / 4 := by rw [← e4]
    rw [arc_of_ge h, e1, ell, e5]
    generalize √(1 - edge ρ / x) = r at *
    generalize √x = P at *
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 < 1 + r := by linarith
    have h3 : 0 < 1 - r ^ 2 := by nlinarith
    rw [← log_mul (by positivity) (by positivity)]
    have h4 : (2 : ℝ) * log ((P + P * r) / 2) = log (((P + P * r) / 2) ^ 2) := by
      rw [log_pow]; norm_num
    rw [h4]
    congr 1
    field_simp
    ring
  rw [pot, prim, min_eq_right hv1, key, level, div_rpow hb.le hx.le]
  field_simp
  ring

lemma pot_le (hρ : 0 < ρ) {x : ℝ} (hx : 0 ≤ x) : pot ρ x ≤ level ρ + 2 * x ^ ρ := by
  rcases le_or_gt x (edge ρ) with h | h
  · exact (pot_of_le hρ hx h).le
  · have hb := edge_pos hρ
    have hx0 : 0 < x := hb.trans h
    have hv : edge ρ / x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hb hx0, (div_lt_one hx0).2 h⟩
    have h1 := ell_le hρ hv
    have h2 : 2 * x ^ ρ = ((edge ρ / x) ^ ρ)⁻¹ * beta ρ 1 := by
      rw [div_rpow hb.le hx0.le, edge_rpow hρ]
      have := beta_one_pos hρ
      field_simp
    rw [pot_of_ge hρ h.le, h2]
    linarith

lemma continuousOn_pot (hρ : 0 < ρ) : ContinuousOn (pot ρ) (Ici 0) := by
  have hb := edge_pos hρ
  have h1 : ContinuousOn (pot ρ) (Icc 0 (edge ρ)) := by
    refine ContinuousOn.congr (f := fun x => level ρ + 2 * x ^ ρ) ?_
      fun x hx => pot_of_le hρ hx.1 hx.2
    exact (continuous_const.add (continuous_const.mul
      (continuous_id.rpow_const fun _ => Or.inr hρ.le))).continuousOn
  have hv : ContinuousOn (fun x => edge ρ / x) (Ici (edge ρ)) :=
    continuousOn_const.div continuousOn_id fun x hx => (hb.trans_le hx).ne'
  have h2 : ContinuousOn (pot ρ) (Ici (edge ρ)) := by
    refine ContinuousOn.congr ?_ fun x hx => pot_of_ge hρ hx
    refine (continuousOn_const.add (continuousOn_ell.comp hv
      fun x hx => div_pos hb (hb.trans_le hx))).add (ContinuousOn.mul (ContinuousOn.inv₀
        (hv.rpow_const fun _ _ => Or.inr hρ.le) fun x hx =>
          (rpow_pos_of_pos (div_pos hb (hb.trans_le hx)) ρ).ne')
        ((continuousOn_beta hρ).comp hv fun x hx => ?_))
    exact ⟨(div_pos hb (hb.trans_le hx)).le, (div_le_one (hb.trans_le hx)).2 hx⟩
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  rwa [Icc_union_Ici_eq_Ici hb.le] at this

section Median

variable {u : ℝ}

/-- The point where the larger node product is evaluated. -/
noncomputable def crit (ρ u : ℝ) : ℝ := edge ρ / u

lemma edge_lt_crit (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) : edge ρ < crit ρ u := by
  rw [crit, lt_div_iff₀ hu.1]; nlinarith [edge_pos hρ, hu.2]

lemma edge_div_crit (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) : edge ρ / crit ρ u = u := by
  have := (edge_pos hρ).ne'
  have := hu.1.ne'
  rw [crit]; field_simp

lemma crit_rpow (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1) :
    crit ρ u ^ ρ = (u ^ ρ)⁻¹ * beta ρ u := by
  rw [crit, div_rpow (edge_pos hρ).le hu.1.le, edge_rpow hρ, ← hm]
  field_simp

/-- The value of the exponent. -/
lemma pot_crit (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1) :
    pot ρ (crit ρ u) = level ρ + crit ρ u ^ ρ + ell u := by
  rw [pot_of_ge hρ (edge_lt_crit hρ hu).le, edge_div_crit hρ hu, crit_rpow hρ hu hm]; ring

lemma edge_rpow_lt_ell (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1) :
    edge ρ ^ ρ < ell u := by
  have := beta_sub_lt_ell hρ hu
  rw [edge_rpow hρ]; linarith

lemma ell_le_crit (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1) :
    ell u ≤ crit ρ u ^ ρ := by
  have := ell_le hρ hu
  rw [crit_rpow hρ hu hm]
  rwa [show beta ρ 1 - beta ρ u = beta ρ u by linarith] at this

lemma hasDerivAt_pot (hρ : 0 < ρ) (hu : u ∈ Ioo (0 : ℝ) 1) (hm : 2 * beta ρ u = beta ρ 1) :
    HasDerivAt (pot ρ) (ρ * crit ρ u ^ (ρ - 1)) (crit ρ u) := by
  have hb := edge_pos hρ
  have hs := hb.trans (edge_lt_crit hρ hu)
  have hsb := edge_lt_crit hρ hu
  have hvu := edge_div_crit hρ hu
  have hv : HasDerivAt (fun x => edge ρ / x) (-edge ρ / crit ρ u ^ 2) (crit ρ u) := by
    have := (hasDerivAt_const (crit ρ u) (edge ρ)).div (hasDerivAt_id (crit ρ u)) hs.ne'
    refine this.congr_deriv ?_
    simp only [id]; ring
  have h1 : HasDerivAt (fun x => ell (edge ρ / x))
      (-(1 / (u * √(1 - u))) * (-edge ρ / crit ρ u ^ 2)) (crit ρ u) :=
    HasDerivAt.comp (h₂ := ell) (crit ρ u) (by rw [hvu]; exact hasDerivAt_ell hu) hv
  have h2 : HasDerivAt (fun x => beta ρ (edge ρ / x))
      (betaWeight ρ u * (-edge ρ / crit ρ u ^ 2)) (crit ρ u) :=
    HasDerivAt.comp (h₂ := beta ρ) (crit ρ u) (by rw [hvu]; exact hasDerivAt_beta hρ hu) hv
  have h3 : HasDerivAt (fun x : ℝ => x ^ ρ / edge ρ ^ ρ) (ρ * crit ρ u ^ (ρ - 1) / edge ρ ^ ρ)
      (crit ρ u) := (hasDerivAt_rpow_const (Or.inl hs.ne')).div_const _
  have h4 := (h1.const_add (level ρ)).add (h3.mul h2)
  have h5 : pot ρ =ᶠ[𝓝 (crit ρ u)] fun x => level ρ + ell (edge ρ / x)
      + x ^ ρ / edge ρ ^ ρ * beta ρ (edge ρ / x) := by
    filter_upwards [Ioi_mem_nhds hsb] with x hx
    rw [pot_of_ge hρ (le_of_lt hx), div_rpow hb.le (hb.trans hx).le, inv_div]
  refine (h4.congr_of_eventuallyEq h5).congr_deriv ?_
  have hbu : edge ρ = u * crit ρ u := by rw [crit]; field_simp [hu.1.ne']
  have hbeta : beta ρ u = edge ρ ^ ρ := by rw [edge_rpow hρ]; linarith
  have hr : 0 < √(1 - u) := sqrt_pos.2 (by linarith [hu.2])
  have e1 : crit ρ u ^ ρ / edge ρ ^ ρ = (u ^ ρ)⁻¹ := by
    rw [hbu, mul_rpow hu.1.le hs.le]
    have := (rpow_pos_of_pos hs ρ).ne'
    field_simp
  have := (rpow_pos_of_pos hb ρ).ne'
  have := (rpow_pos_of_pos hu.1 ρ).ne'
  have := hu.1.ne'
  rw [hvu, hbeta, e1, betaWeight, rpow_sub_one hu.1.ne', div_mul_cancel₀ _ (by assumption)]
  field_simp
  ring

end Median

end ErdosReddyReciprocal
