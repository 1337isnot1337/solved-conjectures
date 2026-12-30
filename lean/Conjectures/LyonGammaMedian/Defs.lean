import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gamma

/-!
# The median of the unit-scale gamma distribution
-/

namespace LyonGammaMedian

open Real Set Filter Topology MeasureTheory intervalIntegral

/-- The unit-scale gamma density kernel. -/
noncomputable def ker (a t : ℝ) : ℝ := t ^ (a - 1) * exp (-t)

/-- `P(a,x) = (∫₀ˣ t^{a-1} e^{-t} dt) / Γ(a)`. -/
noncomputable def P (a x : ℝ) : ℝ := (∫ t in (0:ℝ)..x, ker a t) / Gamma a

lemma ker_pos {a t : ℝ} (ht : 0 < t) : 0 < ker a t :=
  mul_pos (rpow_pos_of_pos ht _) (exp_pos _)

lemma ker_integrableOn {a : ℝ} (ha : 0 < a) : IntegrableOn (ker a) (Ioi 0) := by
  have := GammaIntegral_convergent ha
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  unfold ker; ring

lemma ker_intervalIntegrable {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable (ker a) volume x y := by
  have : IntegrableOn (ker a) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (ker_integrableOn ha)
  have h : uIcc x y ⊆ Ici 0 := fun t ht => le_trans (le_min hx hy) ht.1
  exact (this.mono_set h).intervalIntegrable

lemma integral_ker_Ioi {a : ℝ} (ha : 0 < a) : ∫ t in Ioi 0, ker a t = Gamma a := by
  rw [Gamma_eq_integral ha]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  unfold ker; ring

lemma integral_ker_split {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, ker a t) + ∫ t in Ioi x, ker a t = Gamma a := by
  rw [integral_interval_add_Ioi (ker_integrableOn ha)
    ((ker_integrableOn ha).mono_set (Ioi_subset_Ioi hx)), integral_ker_Ioi ha]

lemma integral_ker_strictMono {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) :
    (∫ t in (0:ℝ)..x, ker a t) < ∫ t in (0:ℝ)..y, ker a t := by
  have hy : 0 ≤ y := hx.trans hxy.le
  rw [← integral_add_adjacent_intervals (ker_intervalIntegrable ha le_rfl hx)
    (ker_intervalIntegrable ha hx hy)]
  have : 0 < ∫ t in x..y, ker a t :=
    intervalIntegral_pos_of_pos_on (ker_intervalIntegrable ha hx hy)
      (fun t ht => ker_pos (hx.trans_lt ht.1)) hxy
  linarith

lemma P_strictMono {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x < y) : P a x < P a y :=
  div_lt_div_of_pos_right (integral_ker_strictMono ha hx hxy) (Gamma_pos_of_pos ha)

lemma P_eq_half_iff {a m : ℝ} (ha : 0 < a) :
    P a m = 1 / 2 ↔ (∫ t in (0:ℝ)..m, ker a t) = Gamma a / 2 := by
  unfold P
  rw [div_eq_iff (Gamma_pos_of_pos ha).ne']
  constructor <;> intro h <;> linarith

lemma exists_median {a : ℝ} (ha : 0 < a) : ∃ m, 0 < m ∧ P a m = 1 / 2 := by
  have hG := Gamma_pos_of_pos ha
  have ht : Tendsto (fun x => ∫ t in (0:ℝ)..x, ker a t) atTop (𝓝 (Gamma a)) := by
    rw [← integral_ker_Ioi ha]
    exact intervalIntegral_tendsto_integral_Ioi 0 (ker_integrableOn ha) tendsto_id
  obtain ⟨X, hX, hX0⟩ := ((ht.eventually (lt_mem_nhds (by linarith : Gamma a / 2 < Gamma a))).and
    (eventually_ge_atTop 0)).exists
  have hc : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, ker a t) (Icc 0 X) := by
    have := continuousOn_primitive_interval' (ker_intervalIntegrable ha le_rfl hX0)
      (left_mem_uIcc (a := (0:ℝ)) (b := X))
    rwa [uIcc_of_le hX0] at this
  obtain ⟨m, hm, hmv⟩ := intermediate_value_Icc hX0 hc
    (show Gamma a / 2 ∈ Icc _ _ by
      simp only [integral_same]; exact ⟨by linarith, hX.le⟩)
  refine ⟨m, lt_of_le_of_ne hm.1 ?_, (P_eq_half_iff ha).2 hmv⟩
  rintro rfl
  simp only [integral_same] at hmv
  linarith

/-- The median `m(a)` of the unit-scale gamma distribution of shape `a`. -/
noncomputable def med (a : ℝ) : ℝ :=
  if ha : 0 < a then Classical.choose (exists_median ha) else 0

lemma med_spec {a : ℝ} (ha : 0 < a) : 0 < med a ∧ P a (med a) = 1 / 2 := by
  unfold med
  rw [dite_eq_left ha]
  exact Classical.choose_spec (exists_median ha)

lemma med_pos {a : ℝ} (ha : 0 < a) : 0 < med a := (med_spec ha).1
lemma P_med {a : ℝ} (ha : 0 < a) : P a (med a) = 1 / 2 := (med_spec ha).2

lemma lt_med_iff {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : x < med a ↔ P a x < 1 / 2 := by
  rw [← P_med ha]
  constructor
  · exact fun h => P_strictMono ha hx h
  · intro h
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with h1 | h1
    · exact lt_asymm h (P_strictMono ha (med_pos ha).le h1)
    · rw [h1] at h; exact lt_irrefl _ h

lemma med_lt_iff {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : med a < x ↔ 1 / 2 < P a x := by
  rw [← P_med ha]
  constructor
  · exact fun h => P_strictMono ha (med_pos ha).le h
  · intro h
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with h1 | h1
    · exact lt_asymm h (P_strictMono ha hx h1)
    · rw [h1] at h; exact lt_irrefl _ h

/-- The median is the only point of `[0,∞)` with `P(a,x) = 1/2`. -/
lemma eq_med {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : P a x = 1 / 2) : x = med a := by
  rcases lt_trichotomy x (med a) with h1 | h1 | h1
  · exact absurd ((lt_med_iff ha hx).1 h1) (by rw [h]; exact lt_irrefl _)
  · exact h1
  · exact absurd ((med_lt_iff ha hx).1 h1) (by rw [h]; exact lt_irrefl _)

/-- The distribution function of Mathlib's gamma measure with shape `a` and rate `1` is `P a`. -/
lemma gammaMeasure_Iic {a x : ℝ} (ha : 0 < a) (hm : 0 < x) :
    ProbabilityTheory.gammaMeasure a 1 (Iic x) = ENNReal.ofReal (P a x) := by
  have hint : IntegrableOn (fun t => ker a t / Gamma a) (Ioc 0 x) :=
    ((ker_integrableOn ha).mono_set Ioc_subset_Ioi_self).div_const _
  have h1 : ProbabilityTheory.gammaMeasure a 1 (Iic (x))
      = ∫⁻ t in Ioc 0 (x), ENNReal.ofReal (ker a t / Gamma a) := by
    rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]; simp
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with t ht
    unfold ProbabilityTheory.gammaPDF ProbabilityTheory.gammaPDFReal
    simp only [indicator, mem_Iic, mem_Ioc]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [ite_eq_right (not_le.2 h), ite_eq_right (fun hc : 0 < t ∧ t ≤ x => lt_asymm h hc.1)]
      simp
    · by_cases h2 : t ≤ x
      · have e : (Gamma a)⁻¹ * t ^ (a - 1) * exp (-t) = ker a t / Gamma a := by
          unfold ker; ring
        simp [h, h.le, h2, e]
      · simp [h2]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, MeasureTheory.integral_div,
    ← integral_of_le hm.le]
  · rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (ker_pos ht.1).le (Gamma_pos_of_pos ha).le

/-- `med a` is a median of that measure. -/
lemma gammaMeasure_med {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.gammaMeasure a 1 (Iic (med a)) = 1 / 2 := by
  rw [gammaMeasure_Iic ha (med_pos ha), P_med ha, ENNReal.ofReal_div_of_pos two_pos]
  simp

/-- A median of `gammaMeasure a 1` is `med a`. -/
lemma eq_med_of_gammaMeasure {a x : ℝ} (ha : 0 < a)
    (h : ProbabilityTheory.gammaMeasure a 1 (Iic x) = 1 / 2) : x = med a := by
  have m0 := med_pos ha
  have hm := gammaMeasure_med ha
  have x0 : 0 < x := by
    by_contra hx
    have h0 : ProbabilityTheory.gammaMeasure a 1 (Iic (0:ℝ)) = 0 := by
      rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iic,
        ← setLIntegral_congr Iio_ae_eq_Iic]
      refine (setLIntegral_congr_fun measurableSet_Iio (fun t ht => ?_)).trans lintegral_zero
      exact ProbabilityTheory.gammaPDF_of_neg ht
    have := measure_mono (μ := ProbabilityTheory.gammaMeasure a 1)
      (Iic_subset_Iic.2 (not_lt.1 hx))
    rw [h, h0] at this
    simp at this
  have e : P a x = 1 / 2 := by
    rw [gammaMeasure_Iic ha x0] at h
    have h2 : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rw [h2] at h
    have P0 : 0 ≤ P a x := by
      have h0 : P a 0 = 0 := by unfold P; rw [intervalIntegral.integral_same, zero_div]
      have := P_strictMono ha le_rfl x0
      linarith
    exact (ENNReal.ofReal_eq_ofReal_iff P0 (by norm_num)).1 h
  exact eq_med ha x0.le e

end LyonGammaMedian
