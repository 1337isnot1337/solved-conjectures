import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finch's class of functions and the uniform integral bound

`Feasible f` is Finch's class `X`; only the values of `f` on `[1, ∞)` matter.
`Feasible.lintegral_le` and `Feasible.integral_le` bound the integral of `1 / f` by 4.
The level sets of `x / f x` are measured by the logarithmic measure `dx / x`.
-/

open Set MeasureTheory

namespace FinchContinuousMaximum

/-- Finch's class `X`: functions continuous on `[1, ∞)` with `f x ≥ x` on `[1, 2)` and
`f x ≥ (y + 1) (x - f y)` whenever `x ≥ 2` and `1 ≤ y ≤ x`. -/
structure Feasible (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici 1)
  init : ∀ x, 1 ≤ x → x < 2 → x ≤ f x
  step : ∀ x y, 2 ≤ x → 1 ≤ y → y ≤ x → (y + 1) * (x - f y) ≤ f x

/-- The integral of `1 / f` over `[1, ∞)`. -/
noncomputable def recipIntegral (f : ℝ → ℝ) : ℝ := ∫ x in Ici (1 : ℝ), 1 / f x

/-- The logarithmic measure `dx / x` on `[1, ∞)`. -/
noncomputable def logMeasure : Measure ℝ :=
  (volume.restrict (Ici (1 : ℝ))).withDensity fun x => ENNReal.ofReal (1 / x)

lemma logMeasure_Icc_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logMeasure (Icc a b) ≤ ENNReal.ofReal (Real.log (b / a)) := by
  rw [logMeasure, withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ x in Icc a b, ENNReal.ofReal (1 / x) ∂(volume.restrict (Ici 1))
      ≤ ∫⁻ x in Icc a b, ENNReal.ofReal (1 / x) :=
        lintegral_mono' (Measure.restrict_mono le_rfl Measure.restrict_le_self) le_rfl
    _ = ENNReal.ofReal (∫ x in Icc a b, 1 / x) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · refine ContinuousOn.integrableOn_Icc ?_
          exact continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          have : 0 < x := ha.trans_le hx.1
          positivity
    _ = ENNReal.ofReal (Real.log (b / a)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
          integral_one_div_of_pos ha (ha.trans_le hab)]

lemma logMeasure_Iio_one : logMeasure (Iio 1) = 0 := by
  rw [logMeasure, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have : Iio (1 : ℝ) ∩ Ici 1 = ∅ := by ext x; simp
  simp [this]

namespace Feasible

variable {f : ℝ → ℝ}

lemma half_le (hf : Feasible f) {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ f x := by
  rcases lt_or_ge x 2 with h | h
  · linarith [hf.init x hx h]
  · have := hf.step x x h hx le_rfl
    nlinarith

lemma pos (hf : Feasible f) {x : ℝ} (hx : 1 ≤ x) : 0 < f x := by
  linarith [hf.half_le hx]

lemma ratio_le (hf : Feasible f) {x : ℝ} (hx : 1 ≤ x) : x / f x ≤ 2 := by
  rw [div_le_iff₀ (hf.pos hx)]; linarith [hf.half_le hx]

/-- Two points of a level set above `2 / t` have ratio less than `2 / t`. -/
lemma level_ratio (hf : Feasible f) {t x z : ℝ} (ht : 0 < t) (ht2 : t < 2)
    (hx1 : 1 ≤ x) (hz1 : 1 ≤ z) (hx : t < x / f x) (hz : t < z / f z) (hRx : 2 / t ≤ x) :
    z < 2 / t * x := by
  by_contra! h
  have hR : 1 < 2 / t := by rwa [lt_div_iff₀ ht, one_mul]
  rw [lt_div_iff₀ (hf.pos hx1)] at hx
  rw [lt_div_iff₀ (hf.pos hz1)] at hz
  have htz : 2 * x ≤ t * z := by
    have := mul_le_mul_of_nonneg_left h ht.le
    have e : t * (2 / t * x) = 2 * x := by field_simp
    linarith
  have htx : 2 ≤ t * x := by
    have := mul_le_mul_of_nonneg_left hRx ht.le
    have e : t * (2 / t) = 2 := by field_simp
    linarith
  have hz2 : 2 ≤ z := by
    by_contra! hc
    have := hf.init z hz1 hc
    have : t < 1 := by nlinarith
    nlinarith
  have hxz : x ≤ z := by nlinarith
  have hs := hf.step z x hz2 hx1 hxz
  have h1 : z / 2 < z - f x := by nlinarith
  have h2 : (x + 1) * (z / 2) < f z := by nlinarith
  nlinarith

lemma logMeasure_level_le (hf : Feasible f) {t : ℝ} (ht : 0 < t) (ht2 : t < 2) :
    logMeasure {x | t < x / f x} ≤ ENNReal.ofReal (2 * Real.log (2 / t)) := by
  have hR : 1 < 2 / t := by rwa [lt_div_iff₀ ht, one_mul]
  have hlog : 0 ≤ Real.log (2 / t) := Real.log_nonneg hR.le
  set S : Set ℝ := {x | 1 ≤ x ∧ 2 / t ≤ x ∧ t < x / f x} with hS
  have hfirst : logMeasure (Icc 1 (2 / t)) ≤ ENNReal.ofReal (Real.log (2 / t)) := by
    simpa using logMeasure_Icc_le one_pos hR.le
  have hsecond : logMeasure S ≤ ENNReal.ofReal (Real.log (2 / t)) := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp [he]
    have hbdd : BddBelow S := ⟨1, fun x hx => hx.1⟩
    have hu1 : 1 ≤ sInf S := le_csInf hne fun x hx => hx.1
    have hu : 0 < sInf S := by linarith
    have hsub : S ⊆ Icc (sInf S) (2 / t * sInf S) := by
      intro z hz
      refine ⟨csInf_le hbdd hz, ?_⟩
      have : z / (2 / t) ≤ sInf S := by
        refine le_csInf hne fun x hx => ?_
        rw [div_le_iff₀ (by linarith)]
        have := hf.level_ratio ht ht2 hx.1 hz.1 hx.2.2 hz.2.2 hx.2.1
        linarith
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    refine (measure_mono hsub).trans ((logMeasure_Icc_le hu (by nlinarith)).trans ?_)
    rw [mul_div_cancel_right₀ _ hu.ne']
  have hcover : {x | t < x / f x} ⊆ Iio 1 ∪ (Icc 1 (2 / t) ∪ S) := by
    intro x hx
    rcases lt_or_ge x 1 with h | h
    · exact Or.inl h
    · rcases le_total x (2 / t) with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h', hx⟩)
  calc logMeasure {x | t < x / f x}
      ≤ logMeasure (Iio 1) + (logMeasure (Icc 1 (2 / t)) + logMeasure S) :=
        (measure_mono hcover).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _))
    _ ≤ 0 + (ENNReal.ofReal (Real.log (2 / t)) + ENNReal.ofReal (Real.log (2 / t))) := by
        rw [logMeasure_Iio_one]
        exact add_le_add le_rfl (add_le_add hfirst hsecond)
    _ = _ := by rw [zero_add, ← ENNReal.ofReal_add hlog hlog]; ring_nf

lemma logMeasure_level_eq_zero (hf : Feasible f) {t : ℝ} (ht2 : 2 ≤ t) :
    logMeasure {x | t < x / f x} = 0 := by
  refine measure_mono_null (fun x hx => ?_) logMeasure_Iio_one
  by_contra h
  have := hf.ratio_le (not_lt.mp h)
  have hx' : t < x / f x := hx
  linarith

end Feasible

lemma intervalIntegrable_log_level :
    IntervalIntegrable (fun t : ℝ => 2 * Real.log (2 / t)) volume 0 2 := by
  have h : IntervalIntegrable (fun t : ℝ => 2 * (Real.log 2 - Real.log t)) volume 0 2 :=
    ((intervalIntegrable_const).sub intervalIntegral.intervalIntegrable_log').const_mul 2
  refine h.congr fun t ht => ?_
  rw [uIoc_of_le (by norm_num)] at ht
  rw [Real.log_div (by norm_num) ht.1.ne']

lemma integral_log_level : ∫ t in (0 : ℝ)..2, 2 * Real.log (2 / t) = 4 := by
  have : ∫ t in (0 : ℝ)..2, 2 * Real.log (2 / t)
      = ∫ t in (0 : ℝ)..2, 2 * (Real.log 2 - Real.log t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le (by norm_num)] at ht
    rw [Real.log_div (by norm_num) ht.1.ne']
  rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const intervalIntegral.intervalIntegrable_log', integral_log,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

namespace Feasible

variable {f : ℝ → ℝ}

lemma aemeasurable (hf : Feasible f) : AEMeasurable f (volume.restrict (Ici 1)) :=
  hf.cont.aemeasurable measurableSet_Ici

/-- The bound of Section 1 as a Lebesgue integral with values in `[0, ∞]`. -/
theorem lintegral_le (hf : Feasible f) :
    ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (1 / f x) ≤ 4 := by
  have hdens : Measurable fun x : ℝ => ENNReal.ofReal (1 / x) := by fun_prop
  have hac : logMeasure ≪ volume.restrict (Ici (1 : ℝ)) := withDensity_absolutelyContinuous _ _
  have hmeas : AEMeasurable (fun x => x / f x) (volume.restrict (Ici (1 : ℝ))) :=
    aemeasurable_id.div hf.aemeasurable
  have hae : ∀ᵐ x ∂(volume.restrict (Ici (1 : ℝ))), 1 ≤ x := ae_restrict_mem measurableSet_Ici
  have h1 : ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (1 / f x)
      = ∫⁻ x, ENNReal.ofReal (x / f x) ∂logMeasure := by
    rw [logMeasure, lintegral_withDensity_eq_lintegral_mul₀ hdens.aemeasurable
      hmeas.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hx0 : 0 < x := by linarith
    have := hf.pos hx
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hnn : 0 ≤ᵐ[logMeasure] fun x => x / f x := by
    refine hac.ae_le ?_
    filter_upwards [hae] with x hx
    have := hf.pos hx
    have : 0 < x := by linarith
    simp only [Pi.zero_apply]
    positivity
  rw [h1, lintegral_eq_lintegral_meas_lt _ hnn (hmeas.mono_ac hac)]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 2 ∪ Ici 2 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro h; rcases lt_or_ge t 2 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hsplit]
  calc ∫⁻ t in Ioo 0 2 ∪ Ici 2, logMeasure {a | t < a / f a}
      ≤ (∫⁻ t in Ioo 0 2, logMeasure {a | t < a / f a})
          + ∫⁻ t in Ici 2, logMeasure {a | t < a / f a} := lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (2 * Real.log (2 / t))) + 0 := by
        refine add_le_add ?_ (le_of_eq ?_)
        · exact setLIntegral_mono' measurableSet_Ioo fun t ht =>
            hf.logMeasure_level_le ht.1 ht.2
        · rw [setLIntegral_congr_fun measurableSet_Ici
            fun t ht => hf.logMeasure_level_eq_zero ht]
          simp
    _ = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 2, 2 * Real.log (2 / t)) := by
        rw [add_zero, ofReal_integral_eq_lintegral_ofReal]
        · have := intervalIntegrable_log_level
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at this
          exact this
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have : 1 ≤ 2 / t := by rw [le_div_iff₀ ht.1]; linarith [ht.2]
          have := Real.log_nonneg this
          simp only [Pi.zero_apply]
          positivity
    _ = 4 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
          integral_log_level]
        norm_num

/-- `1 / f` is integrable on `[1, ∞)` for every feasible `f`. -/
theorem integrable (hf : Feasible f) :
    IntegrableOn (fun x => 1 / f x) (Ici 1) := by
  refine ⟨(aemeasurable_const.div hf.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact hf.lintegral_le.trans_lt (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have := hf.pos hx
    simp only [Pi.zero_apply]
    positivity

/-- Part (ii): the integral of `1 / f` is at most 4 for every feasible `f`. -/
theorem integral_le (hf : Feasible f) : recipIntegral f ≤ 4 := by
  rw [recipIntegral, integral_eq_lintegral_of_nonneg_ae]
  · exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hf.lintegral_le)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have := hf.pos hx
    simp only [Pi.zero_apply]
    positivity
  · exact (aemeasurable_const.div hf.aemeasurable).aestronglyMeasurable

end Feasible

end FinchContinuousMaximum
