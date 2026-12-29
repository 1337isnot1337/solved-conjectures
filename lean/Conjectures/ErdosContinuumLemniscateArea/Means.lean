import Conjectures.ErdosContinuumLemniscateArea.Wirtinger
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar coordinates on discs, inequalities of Poincaré type and disc means of logarithms
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

/-! ### Polar coordinates on a disc -/

lemma circleMap_eq_polar (b : ℂ) (p : ℝ × ℝ) :
    b + Complex.polarCoord.symm p = circleMap b p.1 p.2 := by
  simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]

lemma measurable_circleMap (b : ℂ) : Measurable fun p : ℝ × ℝ => circleMap b p.1 p.2 := by
  unfold circleMap; fun_prop

lemma lintegral_ball_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) (b : ℂ) (ρ : ℝ) :
    ∫⁻ z in ball b ρ, f z = ∫⁻ t in Ioo 0 ρ, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal t * f (circleMap b t θ) := by
  have hF : Measurable ((ball b ρ).indicator f) := hf.indicator measurableSet_ball
  have hm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * (ball b ρ).indicator f (circleMap b p.1 p.2) :=
    measurable_fst.ennreal_ofReal.mul (hF.comp (measurable_circleMap b))
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ b,
    ← Complex.lintegral_comp_polarCoord_symm]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, _ = _
  simp only [circleMap_eq_polar, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases h0 : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from h0)]
    by_cases h1 : t < ρ
    · rw [indicator_of_mem (show t ∈ Ioo 0 ρ from ⟨h0, h1⟩)]
      refine lintegral_congr fun θ => ?_
      rw [indicator_of_mem]
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos h0]
      exact h1
    · rw [indicator_of_notMem (show t ∉ Ioo 0 ρ from fun h => h1 h.2)]
      refine (lintegral_congr fun θ => ?_).trans lintegral_zero
      rw [indicator_of_notMem, mul_zero]
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos h0]
      exact h1
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from h0),
      indicator_of_notMem (show t ∉ Ioo 0 ρ from fun h => h0 h.1)]

/-- An inequality of Poincaré type along rays. -/
lemma poincare_ray {u g : ℂ → ℝ≥0∞} (hu : Measurable u) (hg : Measurable g) {x : ℂ} {d ρ : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ)
    (h : ∀ s ∈ Ioo 0 ρ, ∀ θ, u (circleMap x s θ) ≤ ∫⁻ r in Ioo d ρ, g (circleMap x r θ)) :
    ∫⁻ z in ball x ρ, u z ≤ ENNReal.ofReal (ρ ^ 2 / d) * ∫⁻ z in ball x ρ, g z := by
  have hgm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (circleMap x p.1 p.2) :=
    measurable_fst.ennreal_ofReal.mul (hg.comp (measurable_circleMap x))
  have key : ∀ s ∈ Ioo 0 ρ, ∀ θ, ENNReal.ofReal s * u (circleMap x s θ) ≤
      ENNReal.ofReal (ρ / d) * ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * g (circleMap x r θ) := by
    intro s hs θ
    have hm : Measurable fun r => g (circleMap x r θ) :=
      hg.comp ((measurable_circleMap x).comp (measurable_id.prodMk measurable_const))
    have hm' : Measurable fun r => ENNReal.ofReal r * g (circleMap x r θ) :=
      measurable_id.ennreal_ofReal.mul hm
    calc ENNReal.ofReal s * u (circleMap x s θ)
        ≤ ENNReal.ofReal ρ * ∫⁻ r in Ioo d ρ, g (circleMap x r θ) := by
          gcongr
          · exact hs.2.le
          · exact h s hs θ
      _ ≤ ENNReal.ofReal ρ * ∫⁻ r in Ioo d ρ,
            ENNReal.ofReal (1 / d) * (ENNReal.ofReal r * g (circleMap x r θ)) := by
          refine mul_le_mul_right (setLIntegral_mono (measurable_const.mul hm') fun r hr => ?_) _
          change _ ≤ ENNReal.ofReal (1 / d) * (ENNReal.ofReal r * g (circleMap x r θ))
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine le_mul_of_one_le_left zero_le ?_
          rw [ENNReal.one_le_ofReal, one_div, inv_mul_eq_div, one_le_div₀ hd]
          exact hr.1.le
      _ ≤ ENNReal.ofReal ρ * (ENNReal.ofReal (1 / d) *
            ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * g (circleMap x r θ)) := by
          rw [lintegral_const_mul _ hm']
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hρ.le, mul_one_div]
  have hin : Measurable fun θ => ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * g (circleMap x r θ) :=
    Measurable.lintegral_prod_left' hgm
  rw [lintegral_ball_polar hu, lintegral_ball_polar hg]
  calc ∫⁻ t in Ioo 0 ρ, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal t * u (circleMap x t θ)
      ≤ ∫⁻ _ in Ioo 0 ρ, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (ρ / d) *
          ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * g (circleMap x r θ) :=
        setLIntegral_mono measurable_const fun t ht => lintegral_mono fun θ => key t ht θ
    _ = ENNReal.ofReal (ρ ^ 2 / d) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * g (circleMap x r θ) := by
        rw [setLIntegral_const, lintegral_const_mul _ hin, Real.volume_Ioo, sub_zero, mul_comm,
          ← mul_assoc, ← ENNReal.ofReal_mul hρ.le]
        congr 2; ring
    _ = _ := by
        rw [lintegral_lintegral_swap (f := fun t θ => ENNReal.ofReal t * g (circleMap x t θ))
          hgm.aemeasurable]

/-- An inequality of Poincaré type on circles. -/
lemma poincare_circle {u g : ℂ → ℝ≥0∞} (hu : Measurable u) (hg : Measurable g) {q : ℂ} {ρ : ℝ}
    (h : ∀ t ∈ Ioo 0 ρ, ∀ θ ∈ Ioo (-Real.pi) Real.pi, u (circleMap q t θ) ≤
      ENNReal.ofReal t * ∫⁻ φ in Ioo (-Real.pi) Real.pi, g (circleMap q t φ)) :
    ∫⁻ z in ball q ρ, u z ≤ ENNReal.ofReal (2 * Real.pi * ρ) * ∫⁻ z in ball q ρ, g z := by
  have hgm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (circleMap q p.1 p.2) :=
    measurable_fst.ennreal_ofReal.mul (hg.comp (measurable_circleMap q))
  rw [lintegral_ball_polar hu, lintegral_ball_polar hg, ← lintegral_const_mul _
    (Measurable.lintegral_prod_right' hgm)]
  refine setLIntegral_mono (measurable_const.mul (Measurable.lintegral_prod_right' hgm))
    fun t ht => ?_
  have hm : Measurable fun φ => g (circleMap q t φ) :=
    hg.comp ((measurable_circleMap q).comp (measurable_const.prodMk measurable_id))
  calc ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal t * u (circleMap q t θ)
      ≤ ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ρ * ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal t * g (circleMap q t φ) := by
        refine setLIntegral_mono measurable_const fun θ hθ => ?_
        rw [lintegral_const_mul _ hm]
        gcongr
        · exact ht.2.le
        · exact h t ht θ hθ
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm, ← mul_assoc,
          ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
        congr 2; ring

/-! ### Variation along rays and circles -/

lemma hasDerivAt_along {F : ℂ → ℝ} {dF : ℂ → ℂ}
    (h : ∀ z, HasWirt (fun u => (F u : ℂ)) (dF z) (conj (dF z)) z) {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => F (γ s)) (2 * (dF (γ t) * γ').re) t := by
  have h1 := (HasFDerivAt.comp_hasDerivAt t (h (γ t)) hγ)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine (h2.congr_deriv ?_)
  simp [mul_comm]
  ring

lemma abs_sub_le_integral {F : ℂ → ℝ} {dF : ℂ → ℂ}
    (h : ∀ z, HasWirt (fun u => (F u : ℂ)) (dF z) (conj (dF z)) z) (hc : Continuous dF)
    {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') {k : ℝ}
    (hk : ∀ t, ‖γ' t‖ ≤ k) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ENNReal.ofReal |F (γ t) - F (γ s)| ≤
      ENNReal.ofReal k * ∫⁻ r in Ioo a b, ENNReal.ofReal (2 * ‖dF (γ r)‖) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hcD : Continuous fun r => 2 * (dF (γ r) * γ' r).re :=
    continuous_const.mul (Complex.continuous_re.comp ((hc.comp hγc).mul hγ'))
  have hcN : Continuous fun r => k * (2 * ‖dF (γ r)‖) :=
    continuous_const.mul (continuous_const.mul (hc.comp hγc).norm)
  have h1 : F (γ t) - F (γ s) = ∫ r in s..t, 2 * (dF (γ r) * γ' r).re :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_along h (hγ r))
      (hcD.intervalIntegrable _ _)).symm
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  have h2 : |F (γ t) - F (γ s)| ≤ ∫ r in Ioc a b, k * (2 * ‖dF (γ r)‖) := by
    rw [h1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    calc ∫ r in uIoc s t, ‖2 * (dF (γ r) * γ' r).re‖
        ≤ ∫ r in uIoc s t, k * (2 * ‖dF (γ r)‖) := by
          refine setIntegral_mono hcD.norm.integrableOn_uIoc hcN.integrableOn_uIoc fun r => ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_two]
          calc 2 * |(dF (γ r) * γ' r).re| ≤ 2 * (‖dF (γ r)‖ * ‖γ' r‖) := by
                gcongr; rw [← norm_mul]; exact Complex.abs_re_le_norm _
            _ ≤ 2 * (‖dF (γ r)‖ * k) := by gcongr; exact hk r
            _ = _ := by ring
      _ ≤ ∫ r in Ioc a b, k * (2 * ‖dF (γ r)‖) := by
          refine setIntegral_mono_set hcN.integrableOn_Ioc
            (Eventually.of_forall fun r => by positivity) (Eventually.of_forall
              (Ioc_subset_Ioc (le_min hs.1 ht.1) (max_le hs.2 ht.2)))
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  rw [integral_Ioc_eq_integral_Ioo, integral_const_mul, ENNReal.ofReal_mul hk0,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun r => 2 * ‖dF (γ r)‖)
      ((continuous_const.mul (hc.comp hγc).norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun r => by positivity)]

/-! ### Disc means of the logarithm -/

lemma abs_log_le (t : ℝ) (ht : 0 < t) : |Real.log t| ≤ t + 1 / t := by
  have h1 := Real.log_le_sub_one_of_pos ht
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
  rw [Real.log_inv, inv_eq_one_div] at h2
  have h3 : 0 < 1 / t := by positivity
  rw [abs_le]; constructor <;> linarith

lemma integrableOn_log (a b : ℂ) (ρ : ℝ) :
    IntegrableOn (fun z => Real.log ‖z - a‖) (ball b ρ) := by
  have hm : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  have h : ∀ r : ℝ, IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball 0 r) := by
    intro r
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := r ^ 2 + 1) (by simp) (by simp) ?_
      hm.aestronglyMeasurable
    refine ((ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae
      ((countable_singleton (0 : ℂ)).ae_notMem volume))).mono fun z hz => ?_
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz.2)
    have h1 : ‖z‖ < r := by simpa using hz.1
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, Real.norm_eq_abs]
    refine (abs_log_le _ h0).trans ?_
    rw [le_div_iff₀ h0, add_mul, one_div_mul_cancel h0.ne']
    nlinarith
  have h1 := h (ρ + dist b a)
  have h2 : IntegrableOn (fun z : ℂ => Real.log ‖z - a‖) (ball a (ρ + dist b a)) := by
    have h3 := (measurePreserving_sub_right (volume : Measure ℂ) a).integrableOn_comp_preimage
      (MeasurableEquiv.subRight a).measurableEmbedding (f := fun z : ℂ => Real.log ‖z‖)
      (s := ball 0 (ρ + dist b a))
    have h4 : (fun x => x - a) ⁻¹' ball (0 : ℂ) (ρ + dist b a) = ball a (ρ + dist b a) := by
      ext z; simp [dist_eq_norm]
    rw [h4] at h3
    exact h3.2 h1
  exact h2.mono_set (ball_subset_ball' le_rfl)

lemma integral_circle_log {a b : ℂ} (hab : b ≠ a) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun θ => Real.log ‖circleMap b t θ - a‖) (Ioo (-Real.pi) Real.pi) ∧
    ∫ θ in Ioo (-Real.pi) Real.pi, Real.log ‖circleMap b t θ - a‖ =
      2 * Real.pi * max (Real.log ‖b - a‖) (Real.log t) := by
  have hs : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hci : CircleIntegrable (fun z => Real.log ‖z - a‖) b t :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - a) fun _ _ => by fun_prop
  have hper : Function.Periodic (fun θ => Real.log ‖circleMap b t θ - a‖) (2 * Real.pi) :=
    fun θ => by simp only [periodic_circleMap b t θ]
  have hi : IntervalIntegrable (fun θ => Real.log ‖circleMap b t θ - a‖) volume
      (-Real.pi) Real.pi :=
    (hper.intervalIntegrable₀ Real.two_pi_pos.ne' hci) _ _
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hi).mono_set Ioo_subset_Ioc_self, ?_⟩
  have h1 := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := a) (c := b) ht.ne'
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have h2 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h2
  rw [h2, h1]
  congr 1
  change Real.log t + max 0 (Real.log (t⁻¹ * ‖b - a‖)) = _
  rw [Real.log_mul (inv_ne_zero ht.ne') hs.ne', Real.log_inv]
  rcases le_total (Real.log ‖b - a‖) (Real.log t) with h3 | h3
  · rw [max_eq_right h3, max_eq_left (by linarith), add_zero]
  · rw [max_eq_left h3, max_eq_right (by linarith)]; ring

lemma integral_Ioo_id {ρ : ℝ} (hρ : 0 < ρ) : ∫ t in Ioo 0 ρ, t = ρ ^ 2 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le, integral_id]; ring

/-- The integral of `log |z - a|` over a disc. -/
lemma integral_ball_log {a b : ℂ} (hab : b ≠ a) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun t => t * max (Real.log ‖b - a‖) (Real.log t)) (Ioo 0 ρ) ∧
    ∫ z in ball b ρ, Real.log ‖z - a‖ =
      2 * Real.pi * ∫ t in Ioo 0 ρ, t * max (Real.log ‖b - a‖) (Real.log t) := by
  have hs : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  set s := ‖b - a‖ with hsd
  set M := |Real.log (ρ + s)| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have hMt : ∀ t, 0 < t → t ≤ ρ + s → Real.log t ≤ M := fun t h0 h1 =>
    (Real.log_le_log h0 h1).trans (le_abs_self _)
  have hMz : ∀ z ∈ ball b ρ, Real.log ‖z - a‖ ≤ M := by
    intro z hz
    by_cases h0 : z = a
    · simp [h0, hM0]
    · refine hMt _ (norm_pos_iff.2 (sub_ne_zero.2 h0)) ?_
      rw [mem_ball, dist_eq_norm] at hz
      calc ‖z - a‖ = ‖(z - b) + (b - a)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hmaxM : ∀ t ∈ Ioo 0 ρ, max (Real.log s) (Real.log t) ≤ M := fun t ht =>
    max_le (hMt _ hs (by linarith)) (hMt _ ht.1 (by linarith [ht.2]))
  have hii : ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Ioo 0 ρ, |f t| ≤ |Real.log s| + M) →
      IntegrableOn (fun t => t * f t) (Ioo 0 ρ) := by
    intro f hf hb
    refine Measure.integrableOn_of_bounded (M := ρ * (|Real.log s| + M)) (by simp)
      (measurable_id.mul hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    exact mul_le_mul ht.2.le (hb t ht) (abs_nonneg _) hρ.le
  have hmm : Measurable fun t => max (Real.log s) (Real.log t) :=
    measurable_const.max Real.measurable_log
  have hi1 : IntegrableOn (fun t => t * max (Real.log s) (Real.log t)) (Ioo 0 ρ) := by
    refine hii _ hmm fun t ht => ?_
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log s), le_max_left (Real.log s) (Real.log t)],
      by linarith [hmaxM t ht, abs_nonneg (Real.log s)]⟩
  have hi2 : IntegrableOn (fun t : ℝ => t * M) (Ioo 0 ρ) :=
    hii _ measurable_const fun t _ => by
      rw [abs_of_nonneg hM0]; linarith [abs_nonneg (Real.log s)]
  refine ⟨hi1, ?_⟩
  have hiL := integrableOn_log a b ρ
  have hiM : IntegrableOn (fun _ : ℂ => M) (ball b ρ) := integrableOn_const measure_ball_lt_top.ne
  have hgm : Measurable fun z : ℂ => M - Real.log ‖z - a‖ :=
    measurable_const.sub (Real.measurable_log.comp (measurable_id.sub_const a).norm)
  have hd1 : IntegrableOn (fun z => M - Real.log ‖z - a‖) (ball b ρ) := hiM.sub hiL
  have hd2 : IntegrableOn (fun t => 2 * Real.pi * (t * M - t * max (Real.log s) (Real.log t)))
      (Ioo 0 ρ) := (hi2.sub hi1).const_mul _
  have key : ENNReal.ofReal (∫ z in ball b ρ, (M - Real.log ‖z - a‖)) =
      ENNReal.ofReal (∫ t in Ioo 0 ρ,
        2 * Real.pi * (t * M - t * max (Real.log s) (Real.log t))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hd1
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => sub_nonneg.2 (hMz z hz)),
      ofReal_integral_eq_lintegral_ofReal hd2
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
          have := hmaxM t ht
          have h1 : 0 ≤ t * M - t * max (Real.log s) (Real.log t) := by
            rw [← mul_sub]; exact mul_nonneg ht.1.le (by linarith)
          exact mul_nonneg (by positivity) h1),
      lintegral_ball_polar hgm.ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    obtain ⟨hc1, hc2⟩ := integral_circle_log hab ht.1
    have hcM : IntegrableOn (fun _ : ℝ => M) (Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by simp)
    have hmθ : Measurable fun θ => ENNReal.ofReal (M - Real.log ‖circleMap b t θ - a‖) :=
      (hgm.comp ((measurable_circleMap b).comp
        (measurable_const.prodMk measurable_id))).ennreal_ofReal
    have hd3 : IntegrableOn (fun θ => M - Real.log ‖circleMap b t θ - a‖)
        (Ioo (-Real.pi) Real.pi) := hcM.sub hc1
    rw [lintegral_const_mul _ hmθ, ← ofReal_integral_eq_lintegral_ofReal hd3
      (Eventually.of_forall fun θ => sub_nonneg.2 (hMz _ ?_)), integral_sub hcM hc1, hc2,
      ← ENNReal.ofReal_mul ht.1.le]
    · congr 1
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal
        (by linarith [Real.pi_pos]), smul_eq_mul]
      ring
    · rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos ht.1]
      exact ht.2
  have h1 : 0 ≤ ∫ z in ball b ρ, (M - Real.log ‖z - a‖) :=
    setIntegral_nonneg measurableSet_ball fun z hz => sub_nonneg.2 (hMz z hz)
  have h2 : 0 ≤ ∫ t in Ioo 0 ρ, 2 * Real.pi * (t * M - t * max (Real.log s) (Real.log t)) :=
    setIntegral_nonneg measurableSet_Ioo fun t ht => by
      have := hmaxM t ht
      rw [← mul_sub]
      exact mul_nonneg (by positivity) (mul_nonneg ht.1.le (by linarith))
  have h3 := (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 key
  have h4 : volume.real (ball b ρ) = Real.pi * ρ ^ 2 := by
    rw [measureReal_def, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal hρ.le, mul_comm]
  rw [integral_sub hiM hiL, setIntegral_const, h4, integral_const_mul, integral_sub hi2 hi1,
    integral_mul_const, integral_Ioo_id hρ, smul_eq_mul] at h3
  linarith

lemma volume_real_ball' (b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : volume.real (ball b ρ) = Real.pi * ρ ^ 2 := by
  rw [measureReal_def, Complex.volume_ball]
  simp [ENNReal.toReal_ofReal hρ.le, mul_comm]

lemma integrableOn_Ioo_mul_const (ρ k : ℝ) : IntegrableOn (fun t : ℝ => t * k) (Ioo 0 ρ) :=
  ((continuous_id.mul continuous_const).integrableOn_Icc (a := 0) (b := ρ)).mono_set
    Ioo_subset_Icc_self

lemma disc_log_ge {a b : ℂ} (hab : b ≠ a) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.pi * ρ ^ 2 * Real.log ‖b - a‖ ≤ ∫ z in ball b ρ, Real.log ‖z - a‖ := by
  obtain ⟨h1, h2⟩ := integral_ball_log hab hρ
  have h3 := setIntegral_mono_on (integrableOn_Ioo_mul_const ρ (Real.log ‖b - a‖)) h1
    measurableSet_Ioo fun t ht => mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1.le
  rw [integral_mul_const, integral_Ioo_id hρ] at h3
  rw [h2]
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le]

lemma disc_log_le {a b : ℂ} (hab : b ≠ a) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z in ball b ρ, Real.log ‖z - a‖ ≤
      Real.pi * ρ ^ 2 * max (Real.log ‖b - a‖) (Real.log ρ) := by
  obtain ⟨h1, h2⟩ := integral_ball_log hab hρ
  have h3 := setIntegral_mono_on h1
    (integrableOn_Ioo_mul_const ρ (max (Real.log ‖b - a‖) (Real.log ρ)))
    measurableSet_Ioo fun t ht => mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (Real.log_le_log ht.1 ht.2.le)) ht.1.le
  rw [integral_mul_const, integral_Ioo_id hρ] at h3
  rw [h2]
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le]

lemma disc_log_ge_near {a b : ℂ} (hab : b ≠ a) {ρ : ℝ} (hρ : 0 < ρ) (hs : ‖b - a‖ ≤ ρ / 2) :
    Real.pi * ρ ^ 2 * (Real.log ‖b - a‖ + 1 / 8) ≤ ∫ z in ball b ρ, Real.log ‖z - a‖ := by
  obtain ⟨h1, h2⟩ := integral_ball_log hab hρ
  have hs0 : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  set s := ‖b - a‖ with hsd
  have hi : IntegrableOn ((Ioo (3 * ρ / 4) ρ).indicator fun _ => 3 * ρ / 4 * (1 / 3)) (Ioo 0 ρ) :=
    (integrableOn_const (by simp)).indicator measurableSet_Ioo
  have h3 := setIntegral_mono_on ((integrableOn_Ioo_mul_const ρ (Real.log s)).add hi) h1
    measurableSet_Ioo fun t ht => ?_
  · rw [integral_add' (integrableOn_Ioo_mul_const ρ (Real.log s)) hi, integral_mul_const,
      integral_Ioo_id hρ, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
      (Ioo_subset_Ioo_left (by linarith)), setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h3
    rw [h2]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le]
  · simp only [Pi.add_apply]
    by_cases h4 : t ∈ Ioo (3 * ρ / 4) ρ
    · rw [indicator_of_mem h4]
      have h5 : 1 / 3 ≤ Real.log t - Real.log s := by
        have h6 := Real.log_le_sub_one_of_pos (div_pos hs0 ht.1)
        have h7 : s / t ≤ 2 / 3 := by rw [div_le_div_iff₀ ht.1 (by norm_num)]; linarith [h4.1]
        rw [Real.log_div hs0.ne' ht.1.ne'] at h6
        linarith
      have h8 : 3 * ρ / 4 * (1 / 3) ≤ t * (Real.log t - Real.log s) :=
        mul_le_mul h4.1.le h5 (by norm_num) ht.1.le
      calc t * Real.log s + 3 * ρ / 4 * (1 / 3) ≤ t * Real.log t := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1.le
    · rw [indicator_of_notMem h4, add_zero]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1.le

end

end ErdosContinuumLemniscateArea
