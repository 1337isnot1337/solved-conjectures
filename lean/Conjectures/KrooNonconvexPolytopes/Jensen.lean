import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Jensen's inequality on a line

Lemma 4 of the written proof: for a real polynomial `P` with `P(0) ≠ 0` and `s > 0`, the number
`log |P(0)|` is at most the mean of `log |P(s / cos θ)|` over a period.
-/

open Set Filter Topology Polynomial MeasureTheory Real
open scoped Interval

namespace KrooNonconvexPolytopes

/-- Jensen's inequality for a complex polynomial on the unit circle. -/
lemma log_norm_eval_zero_le (H : ℂ[X]) (h0 : H.eval 0 ≠ 0) :
    log ‖H.eval 0‖ ≤ H.logMahlerMeasure := by
  have han : AnalyticOnNhd ℂ (fun z ↦ H.eval z) (Metric.closedBall 0 |1|) :=
    (analyticOnNhd_id.aeval_polynomial H).mono (subset_univ _)
  have h := AnalyticOnNhd.circleAverage_log_norm (c := 0) one_ne_zero han h0
  rw [Polynomial.logMahlerMeasure_def, h]
  refine le_add_of_nonneg_left (finsum_nonneg fun u ↦ ?_)
  by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
  · refine mul_nonneg ?_ ?_
    · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han) u
    · simp only [zero_sub, norm_neg, one_mul]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · refine log_nonneg ((one_le_inv₀ (norm_pos_iff.2 hu0)).2 ?_)
        simpa using hu
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    simp

/-- The polynomial `(1 + w ^ 2) ^ N P(2 s w / (1 + w ^ 2))`. -/
noncomputable def liftPoly (P : ℝ[X]) (N : ℕ) (s : ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), C (P.coeff j : ℂ) * (C (2 * s : ℂ) * X) ^ j * (1 + X ^ 2) ^ (N - j)

lemma eval_liftPoly (P : ℝ[X]) {N : ℕ} (hN : P.natDegree ≤ N) (s : ℝ) (w : ℂ) {t : ℝ}
    (h : 2 * s * w = t * (1 + w ^ 2)) :
    (liftPoly P N s).eval w = (1 + w ^ 2) ^ N * (P.eval t : ℝ) := by
  rw [liftPoly, eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  rw [h, mul_pow]
  calc _ = (P.coeff j : ℂ) * t ^ j * ((1 + w ^ 2) ^ j * (1 + w ^ 2) ^ (N - j)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hj']; ring

lemma circleMap_identity (θ : ℝ) :
    1 + circleMap 0 1 θ ^ 2 = 2 * (Real.cos θ : ℂ) * circleMap 0 1 θ := by
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_cos, Complex.cos]
  have h : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination -h

lemma ae_cos_ne_zero : ∀ᵐ θ : ℝ, Real.cos θ ≠ 0 := by
  have : {θ : ℝ | Real.cos θ = 0}.Countable := by
    have : {θ : ℝ | Real.cos θ = 0} ⊆ range fun k : ℤ ↦ (2 * k + 1) * π / 2 := by
      intro θ hθ
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hθ
      exact ⟨k, hk.symm⟩
    exact (countable_range _).mono this
  filter_upwards [this.ae_notMem volume] with θ hθ using hθ

/-- `log ‖H‖` on the unit circle, where `H` is the lifted polynomial. -/
lemma log_norm_liftPoly (P : ℝ[X]) {N : ℕ} (hN : P.natDegree ≤ N) (s θ : ℝ)
    (hθ : Real.cos θ ≠ 0) (hP : P.eval (s / Real.cos θ) ≠ 0) :
    log ‖(liftPoly P N s).eval (circleMap 0 1 θ)‖ =
      N * log ‖(1 + X ^ 2 : ℂ[X]).eval (circleMap 0 1 θ)‖ + log |P.eval (s / Real.cos θ)| := by
  have hw : circleMap 0 1 θ ≠ 0 := by simp
  have hc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have key : 2 * (s : ℂ) * circleMap 0 1 θ
      = ((s / Real.cos θ : ℝ) : ℂ) * (1 + circleMap 0 1 θ ^ 2) := by
    rw [circleMap_identity]; push_cast
    rw [Complex.ofReal_cos] at hc; field_simp
  have h1 : 1 + circleMap 0 1 θ ^ 2 ≠ 0 := by
    rw [circleMap_identity]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc) hw
  rw [eval_liftPoly P hN s _ key, norm_mul, norm_pow, log_mul, log_pow, Complex.norm_real,
    Real.norm_eq_abs]
  · simp
  · exact pow_ne_zero _ (norm_ne_zero_iff.2 h1)
  · exact norm_ne_zero_iff.2 (by exact_mod_cast hP)

lemma logMahlerMeasure_one_add_sq : (1 + X ^ 2 : ℂ[X]).logMahlerMeasure = 0 := by
  have h : (1 + X ^ 2 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) := by
    have : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by rw [← C_mul]; simp
    linear_combination this
  rw [h, logMahlerMeasure_mul_eq_add_logMahlerMeasure
    (mul_ne_zero (X_sub_C_ne_zero _) (X_add_C_ne_zero _)), logMahlerMeasure_X_sub_C,
    logMahlerMeasure_X_add_C]
  simp

/-- The points `θ` with `P(s / cos θ) = 0` form a null set. -/
lemma ae_eval_ne_zero (P : ℝ[X]) (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ θ : ℝ, Real.cos θ ≠ 0 ∧ P.eval (s / Real.cos θ) ≠ 0 := by
  have h2 : ∀ t : ℝ, ∀ᵐ θ : ℝ, Real.cos θ ≠ 0 → s / Real.cos θ ≠ t := by
    intro t
    have hc : {θ : ℝ | Real.cos θ = s / t}.Countable := by
      by_cases hne : ∃ α, Real.cos α = s / t
      · obtain ⟨α, hα⟩ := hne
        have : {θ : ℝ | Real.cos θ = s / t} ⊆
            (range fun k : ℤ ↦ 2 * k * π + α) ∪ range fun k : ℤ ↦ 2 * k * π - α := by
          intro θ hθ
          rw [mem_ofPred_eq, ← hα, Real.cos_eq_cos_iff] at hθ
          obtain ⟨k, hk | hk⟩ := hθ
          · left; exact ⟨-k, by simp only; push_cast; linarith⟩
          · right; exact ⟨k, by simp only; linarith⟩
        exact ((countable_range _).union (countable_range _)).mono this
      · convert countable_empty
        exact eq_empty_of_forall_notMem fun θ hθ ↦ hne ⟨θ, hθ⟩
    filter_upwards [hc.ae_notMem volume] with θ hθ h0 h
    apply hθ
    rw [← h]; field_simp
  have h3 : ∀ᵐ θ : ℝ, ∀ t ∈ P.roots.toFinset, Real.cos θ ≠ 0 → s / Real.cos θ ≠ t := by
    exact (Filter.eventually_all_finset _).2 fun t _ ↦ h2 t
  filter_upwards [ae_cos_ne_zero, h3] with θ h0 h
  refine ⟨h0, fun hz ↦ h _ ?_ h0 rfl⟩
  simp [hP, hz]

/-- `log |P(s / cos θ)|` is integrable over a period. -/
lemma intervalIntegrable_log (P : ℝ[X]) (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun θ ↦ log |P.eval (s / Real.cos θ)|) volume 0 (2 * π) := by
  have h1 := (liftPoly P P.natDegree s).intervalIntegrable_mahlerMeasure
  have h2 := (1 + X ^ 2 : ℂ[X]).intervalIntegrable_mahlerMeasure
  refine (h1.sub (h2.const_mul (P.natDegree : ℝ))).congr_ae ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_eval_ne_zero P hP hs] with θ hθ
  rw [log_norm_liftPoly P le_rfl s θ hθ.1 hθ.2]
  ring

/-- **Lemma 4, first form.** For a real polynomial `P` with `P(0) ≠ 0` and `s > 0`,
`log |P(0)|` is at most the mean of `log |P(s / cos θ)|` over `0 ≤ θ ≤ 2 π`. -/
theorem log_abs_eval_zero_le (P : ℝ[X]) (h0 : P.eval 0 ≠ 0) {s : ℝ} (hs : 0 < s) :
    log |P.eval 0| ≤ 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, log |P.eval (s / Real.cos θ)| := by
  have hP : P ≠ 0 := by rintro rfl; simp at h0
  set H := liftPoly P P.natDegree s with hH
  have hH0 : H.eval 0 = (P.eval 0 : ℝ) := by
    have := eval_liftPoly P le_rfl s 0 (t := 0) (by simp)
    rw [← hH] at this
    simpa using this
  have h1 := log_norm_eval_zero_le H (by rw [hH0]; exact_mod_cast h0)
  rw [hH0, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 := logMahlerMeasure_one_add_sq
  rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul] at h2 ⊢
  have h3 : ∫ θ in (0 : ℝ)..2 * π, log ‖H.eval (circleMap 0 1 θ)‖ =
      ∫ θ in (0 : ℝ)..2 * π, (P.natDegree * log ‖(1 + X ^ 2 : ℂ[X]).eval (circleMap 0 1 θ)‖
        + log |P.eval (s / Real.cos θ)|) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_eval_ne_zero P hP hs] with θ hθ _
    exact log_norm_liftPoly P le_rfl s θ hθ.1 hθ.2
  rw [h3, intervalIntegral.integral_add ((intervalIntegrable_mahlerMeasure _).const_mul _)
    (intervalIntegrable_log P hP hs), intervalIntegral.integral_const_mul]
  have h4 : ∫ θ in (0 : ℝ)..2 * π, log ‖(1 + X ^ 2 : ℂ[X]).eval (circleMap 0 1 θ)‖ = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by positivity)
    · exact h
  rw [h4]; simp

/-- The integrand is symmetric about `θ = π`. -/
lemma integral_period_eq (P : ℝ[X]) (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∫ θ in (0 : ℝ)..2 * π, log |P.eval (s / Real.cos θ)| =
      2 * ∫ θ in (0 : ℝ)..π, log |P.eval (s / Real.cos θ)| := by
  have hi := intervalIntegrable_log P hP hs
  have h1 : ∫ θ in π..2 * π, log |P.eval (s / Real.cos θ)| =
      ∫ θ in (0 : ℝ)..π, log |P.eval (s / Real.cos θ)| := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun θ ↦ log |P.eval (s / Real.cos θ)|) (2 * π)
    simp only [Real.cos_two_pi_sub, sub_zero] at h
    rw [h, show 2 * π - π = π by ring]
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [mem_uIcc]; left; constructor <;> linarith)))
    (hi.mono_set (uIcc_subset_uIcc (by rw [mem_uIcc]; left; constructor <;> linarith)
      right_mem_uIcc)), h1]
  ring

/-- **Lemma 4, second form.** The mean over `θ` is an integral over the real line outside
`[-s, s]`, by the substitution `t = s / cos θ`. -/
theorem mean_log_eq_integral (P : ℝ[X]) (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, log |P.eval (s / Real.cos θ)| =
      1 / π * ∫ t in {t : ℝ | s < |t|}, log |P.eval t| * (s / (|t| * √(t ^ 2 - s ^ 2))) := by
  rw [integral_period_eq P hP hs]
  set S : Set ℝ := Ioo 0 π \ {π / 2} with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.diff (measurableSet_singleton _)
  have hcos : ∀ θ ∈ S, Real.cos θ ≠ 0 := by
    intro θ hθ h
    apply hθ.2
    have : Real.cos θ = Real.cos (π / 2) := by rw [h, Real.cos_pi_div_two]
    exact Real.injOn_cos ⟨hθ.1.1.le, hθ.1.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ this
  have hsin : ∀ θ ∈ S, 0 < Real.sin θ := fun θ hθ ↦ Real.sin_pos_of_mem_Ioo hθ.1
  have hd : ∀ θ ∈ S, HasDerivWithinAt (fun θ ↦ s / Real.cos θ)
      (s * Real.sin θ / Real.cos θ ^ 2) S θ := by
    intro θ hθ
    have := ((Real.hasDerivAt_cos θ).fun_inv (hcos θ hθ)).const_mul s
    refine (this.congr_deriv ?_).hasDerivWithinAt.congr_of_mem (fun x _ ↦ ?_) hθ
    · ring
    · rw [div_eq_mul_inv]
  have hinj : InjOn (fun θ ↦ s / Real.cos θ) S := by
    intro x hx y hy hxy
    refine Real.injOn_cos ⟨hx.1.1.le, hx.1.2.le⟩ ⟨hy.1.1.le, hy.1.2.le⟩ ?_
    have h1 := hcos x hx
    have h2 := hcos y hy
    simp only at hxy
    rw [div_eq_div_iff h1 h2] at hxy
    exact (mul_left_cancel₀ hs.ne' hxy).symm
  have himg : (fun θ ↦ s / Real.cos θ) '' S = {t : ℝ | s < |t|} := by
    ext t
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := abs_pos.2 (hcos θ hθ)
      have h2 : |Real.cos θ| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]
        nlinarith [Real.sin_sq_add_cos_sq θ, pow_pos (hsin θ hθ) 2]
      change s < |s / Real.cos θ|
      rw [abs_div, abs_of_pos hs, lt_div_iff₀ h1]
      nlinarith
    · intro ht
      change s < |t| at ht
      have htp : 0 < |t| := hs.trans ht
      have ht0 : t ≠ 0 := abs_pos.1 htp
      have hst : |s / t| < 1 := by
        rw [abs_div, abs_of_pos hs, div_lt_one htp]; exact ht
      rw [abs_lt] at hst
      have hc := Real.cos_arccos hst.1.le hst.2.le
      refine ⟨Real.arccos (s / t), ⟨⟨Real.arccos_pos.2 hst.2, ?_⟩, ?_⟩, ?_⟩
      · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h ↦ ?_
        rw [h, Real.cos_pi] at hc
        linarith [hst.1]
      · intro h
        rw [mem_singleton_iff.1 h, Real.cos_pi_div_two] at hc
        exact div_ne_zero hs.ne' ht0 hc.symm
      · simp only [hc]
        field_simp
  have h1 := integral_image_eq_integral_abs_deriv_smul hSm hd hinj
    (fun t ↦ log |P.eval t| * (s / (|t| * √(t ^ 2 - s ^ 2))))
  rw [himg] at h1
  rw [h1]
  have h2 : ∫ θ in S, |s * Real.sin θ / Real.cos θ ^ 2| • (log |P.eval (s / Real.cos θ)| *
      (s / (|s / Real.cos θ| * √((s / Real.cos θ) ^ 2 - s ^ 2)))) =
      ∫ θ in S, log |P.eval (s / Real.cos θ)| := by
    refine setIntegral_congr_fun hSm fun θ hθ ↦ ?_
    have hc := hcos θ hθ
    have hsn := hsin θ hθ
    have hca := abs_pos.2 hc
    have h3 : √((s / Real.cos θ) ^ 2 - s ^ 2) = s * Real.sin θ / |Real.cos θ| := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_mul_div_comm, abs_mul_abs_self]
      field_simp
      rw [Real.sin_sq]
    have h4 : |s * Real.sin θ / Real.cos θ ^ 2| = s * Real.sin θ / |Real.cos θ| ^ 2 := by
      rw [abs_div, abs_of_pos (mul_pos hs hsn), abs_pow]
    simp only [smul_eq_mul]
    rw [h3, h4, abs_div, abs_of_pos hs]
    field_simp
  rw [h2, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have h5 : ∫ θ in S, log |P.eval (s / Real.cos θ)| =
      ∫ θ in Ioo 0 π, log |P.eval (s / Real.cos θ)| :=
    setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton _))
  rw [h5]
  have := Real.pi_ne_zero
  field_simp

/-- The two functions in the folded form of Lemma 4 are integrable. -/
lemma intervalIntegrable_log_sin (P : ℝ[X]) (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun u ↦ log |P.eval (s / Real.sin u)|) volume 0 (π / 2) ∧
    IntervalIntegrable (fun u ↦ log |P.eval (-(s / Real.sin u))|) volume 0 (π / 2) := by
  have hi := intervalIntegrable_log P hP hs
  have hpi := Real.pi_pos
  constructor
  · have h := (hi.mono_set (c := π / 2) (d := 0) (uIcc_subset_uIcc
      (by rw [mem_uIcc]; left; constructor <;> linarith) left_mem_uIcc)).comp_sub_left (π / 2)
    simpa only [Real.cos_pi_div_two_sub, sub_self, sub_zero] using h
  · have h := (hi.mono_set (c := π / 2) (d := π) (uIcc_subset_uIcc
      (by rw [mem_uIcc]; left; constructor <;> linarith)
      (by rw [mem_uIcc]; left; constructor <;> linarith))).comp_add_right (π / 2)
    simp only [Real.cos_add_pi_div_two, sub_self, div_neg] at h
    rwa [show π - π / 2 = π / 2 by ring] at h

/-- Lemma 4 folded to a quarter period, with `sin` in place of `cos`. -/
lemma pi_mul_log_le (P : ℝ[X]) (h0 : P.eval 0 ≠ 0) {s : ℝ} (hs : 0 < s) :
    π * log |P.eval 0| ≤ ∫ u in (0 : ℝ)..π / 2,
      (log |P.eval (s / Real.sin u)| + log |P.eval (-(s / Real.sin u))|) := by
  have hP : P ≠ 0 := by rintro rfl; simp at h0
  have hpi := Real.pi_pos
  have hi := intervalIntegrable_log P hP hs
  have h := log_abs_eval_zero_le P h0 hs
  rw [integral_period_eq P hP hs, ← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [mem_uIcc]; left; constructor <;> linarith)))
    (hi.mono_set (uIcc_subset_uIcc (by rw [mem_uIcc]; left; constructor <;> linarith)
      (by rw [mem_uIcc]; left; constructor <;> linarith)))] at h
  obtain ⟨h1, h2⟩ := intervalIntegrable_log_sin P hP hs
  rw [intervalIntegral.integral_add h1 h2]
  have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
    (fun θ ↦ log |P.eval (s / Real.cos θ)|) (π / 2)
  have h4 := intervalIntegral.integral_comp_add_right (a := 0) (b := π / 2)
    (fun θ ↦ log |P.eval (s / Real.cos θ)|) (π / 2)
  simp only [Real.cos_pi_div_two_sub, sub_zero, sub_self] at h3
  simp only [Real.cos_add_pi_div_two, div_neg, zero_add, add_halves] at h4
  rw [h3, h4]
  calc π * log |P.eval 0| ≤ π * _ := mul_le_mul_of_nonneg_left h hpi.le
    _ = _ := by field_simp

end KrooNonconvexPolytopes
