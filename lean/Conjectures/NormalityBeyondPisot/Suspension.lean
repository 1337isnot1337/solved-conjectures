import Conjectures.NormalityBeyondPisot.PeriodicSet
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff
import Mathlib.Dynamics.Ergodic.Function

/-!
# Factors of suspensions

Curves `h ↦ Φ (q, h)` over an ergodic base map `T` with a roof `R`, such that the curve of `q` runs
into the curve of `T q` after the time `R q`, and such that a semiflow `S` moves along the curves.
The normalized occupation measure is invariant. The time averages along almost every curve
converge to it, and one time of the flow is ergodic if the base has no nontrivial cocycle.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace NormalityBeyondPisot

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Curves over a base map with a bounded positive roof. -/
structure Suspension (m : Measure Ω) (T : Ω → Ω) (R : Ω → ℝ) (Φ : Ω × ℝ → X) (S : ℝ → X → X) (B : ℝ) : Prop where
  base : Ergodic T m
  mR : Measurable R
  pos : ∀ q, 0 < R q
  le : ∀ q, R q ≤ B
  mΦ : Measurable Φ
  mS : ∀ u, 0 ≤ u → Measurable (S u)
  step : ∀ q h, 0 ≤ h → Φ (T q, h) = Φ (q, h + R q)
  flow : ∀ q h w, 0 ≤ h → 0 ≤ w → S w (Φ (q, h)) = Φ (q, h + w)

/-- The normalized occupation measure of the curves up to the roof. -/
noncomputable def occupation (m : Measure Ω) (R : Ω → ℝ) (Φ : Ω × ℝ → X) : Measure X :=
  (ENNReal.ofReal (∫ q, R q ∂m))⁻¹ • ((m.prod volume).restrict {r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ R r.1}).map Φ

lemma abs_curve_le {k : ℝ → ℝ} {C : ℝ} (hC : ∀ h, |k h| ≤ C) {a a' : ℝ} (h : a ≤ a') :
    |∫ h in a..a', k h| ≤ C * (a' - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a') (C := C) (f := k) fun h _ => hC h
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)] at this

namespace Suspension

variable {m : Measure Ω} [IsProbabilityMeasure m] {T : Ω → Ω} {R : Ω → ℝ} {Φ : Ω × ℝ → X} {S : ℝ → X → X} {B : ℝ}
  (H : Suspension m T R Φ S B)
include H

lemma integrable_roof : Integrable R m :=
  Integrable.of_bound H.mR.aestronglyMeasurable B (Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (H.pos q).le]; exact H.le q)

lemma mean_pos : 0 < ∫ q, R q ∂m := by
  refine (integral_pos_iff_support_of_nonneg (fun q => (H.pos q).le) H.integrable_roof).2 ?_
  have : Function.support R = univ := eq_univ_of_forall fun q => (H.pos q).ne'
  rw [this, measure_univ]; exact one_pos

omit [IsProbabilityMeasure m] in
lemma measurableSet_under : MeasurableSet {r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ R r.1} :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (H.mR.comp measurable_fst))

lemma measure_under : (m.prod volume) {r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ R r.1} = ENNReal.ofReal (∫ q, R q ∂m) := by
  rw [Measure.prod_apply H.measurableSet_under, ofReal_integral_eq_lintegral_ofReal H.integrable_roof
    (Eventually.of_forall fun q => (H.pos q).le)]
  refine lintegral_congr fun q => ?_
  have : Prod.mk q ⁻¹' {r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ R r.1} = Ioc 0 (R q) := rfl
  rw [this, Real.volume_Ioc, sub_zero]

lemma isProbabilityMeasure : IsProbabilityMeasure (occupation m R Φ) := ⟨by
  have h := ENNReal.ofReal_pos.2 H.mean_pos
  rw [occupation, Measure.smul_apply, Measure.map_apply H.mΦ MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, H.measure_under, smul_eq_mul, ENNReal.inv_mul_cancel h.ne' ENNReal.ofReal_ne_top]⟩

variable {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
include hg hC

omit [IsProbabilityMeasure m] in
lemma intervalIntegrable (q : Ω) (a a' : ℝ) : IntervalIntegrable (fun h => g (Φ (q, h))) volume a a' := by
  have h1 : Measurable fun h => g (Φ (q, h)) := hg.comp (H.mΦ.comp (measurable_const.prodMk measurable_id))
  exact (intervalIntegrable_const (c := C)).mono_fun h1.aestronglyMeasurable (Eventually.of_forall fun h => by
    simp only [Real.norm_eq_abs]; exact (hC _).trans (le_abs_self C))

omit [IsProbabilityMeasure m] hC in
/-- The integral along the curve up to a measurable time. -/
lemma measurable_integral {a : Ω → ℝ} (ha : Measurable a) (ha0 : ∀ q, 0 ≤ a q) :
    Measurable fun q => ∫ h in (0 : ℝ)..a q, g (Φ (q, h)) := by
  have h1 : MeasurableSet {r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ a r.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (ha.comp measurable_fst))
  have h2 := ((hg.comp H.mΦ).indicator h1).stronglyMeasurable.integral_prod_right' (ν := volume)
  have e : (fun q => ∫ h in (0 : ℝ)..a q, g (Φ (q, h)))
      = fun q => ∫ h, {r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ a r.1}.indicator (g ∘ Φ) (q, h) := by
    ext1 q
    rw [intervalIntegral.integral_of_le (ha0 q), ← integral_indicator measurableSet_Ioc]
    rfl
  rw [e]
  exact h2.measurable

lemma integrable_integral {a : Ω → ℝ} (ha : Measurable a) (ha0 : ∀ q, 0 ≤ a q) {A : ℝ} (hA : ∀ q, a q ≤ A) :
    Integrable (fun q => ∫ h in (0 : ℝ)..a q, g (Φ (q, h))) m :=
  Integrable.of_bound (H.measurable_integral hg ha ha0).aestronglyMeasurable (C * A) (Eventually.of_forall fun q => by
    have h0 := (abs_nonneg _).trans (hC (Φ (q, 0)))
    refine (abs_curve_le (fun _ => hC _) (ha0 q)).trans ?_
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hA q) h0)

/-- The integral against the occupation measure. -/
theorem integral_occupation :
    ∫ x, g x ∂(occupation m R Φ) = (∫ q, R q ∂m)⁻¹ * ∫ q, (∫ h in (0 : ℝ)..R q, g (Φ (q, h))) ∂m := by
  have hU := H.measurableSet_under
  have hgΦ := hg.comp H.mΦ
  have hi : Integrable ({r : Ω × ℝ | 0 < r.2 ∧ r.2 ≤ R r.1}.indicator (g ∘ Φ)) (m.prod volume) := by
    rw [integrable_indicator_iff hU]
    refine Measure.integrableOn_of_bounded (M := C) ?_ hgΦ.aestronglyMeasurable (Eventually.of_forall fun r => hC _)
    rw [H.measure_under]; exact ENNReal.ofReal_ne_top
  rw [occupation, integral_smul_measure, integral_map H.mΦ.aemeasurable hg.aestronglyMeasurable,
    ← integral_indicator hU, ENNReal.toReal_inv, ENNReal.toReal_ofReal H.mean_pos.le, smul_eq_mul]
  congr 1
  refine (integral_prod _ hi).trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
  simp only
  rw [intervalIntegral.integral_of_le (H.pos q).le, ← integral_indicator measurableSet_Ioc]
  rfl

omit [IsProbabilityMeasure m] in
/-- Running through one roof. -/
lemma integral_roof_add (q : Ω) {w : ℝ} (hw : 0 ≤ w) :
    ∫ h in (0 : ℝ)..R q + w, g (Φ (q, h))
      = (∫ h in (0 : ℝ)..R q, g (Φ (q, h))) + ∫ h in (0 : ℝ)..w, g (Φ (T q, h)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (H.intervalIntegrable hg hC q 0 (R q))
    (H.intervalIntegrable hg hC q (R q) (R q + w))]
  congr 1
  have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := w) (fun h => g (Φ (q, h))) (R q)
  rw [zero_add, add_comm w] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun h hh => ?_
  rw [uIcc_of_le hw] at hh
  simp only [H.step q h hh.1]

omit hg hC in
/-- **The occupation measure is invariant.** -/
theorem measurePreserving {w : ℝ} (hw : 0 ≤ w) : MeasurePreserving (S w) (occupation m R Φ) (occupation m R Φ) := by
  have hP := H.isProbabilityMeasure
  refine ⟨H.mS w hw, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (H.mS w hw) hA]
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  set g : X → ℝ := A.indicator fun _ => 1 with hgd
  have hg : Measurable g := measurable_const.indicator hA
  have hC : ∀ x, |g x| ≤ 1 := fun x => by simp only [hgd, indicator]; split_ifs <;> simp
  have hg' : Measurable fun x => g (S w x) := hg.comp (H.mS w hw)
  have e1 : (occupation m R Φ).real A = ∫ x, g x ∂(occupation m R Φ) := by
    rw [hgd, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have e2 : (occupation m R Φ).real (S w ⁻¹' A) = ∫ x, g (S w x) ∂(occupation m R Φ) := by
    have : (fun x => g (S w x)) = (S w ⁻¹' A).indicator fun _ => 1 := rfl
    rw [this, integral_indicator_const _ (H.mS w hw hA), smul_eq_mul, mul_one]
  rw [e1, e2, H.integral_occupation hg hC, H.integral_occupation hg' fun x => hC _]
  congr 1
  have h1 : ∀ q, ∫ h in (0 : ℝ)..R q, g (S w (Φ (q, h)))
      = (∫ h in (0 : ℝ)..R q, g (Φ (q, h)))
        + ((∫ h in (0 : ℝ)..w, g (Φ (T q, h))) - ∫ h in (0 : ℝ)..w, g (Φ (q, h))) := by
    intro q
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := R q) (fun h => g (Φ (q, h))) w
    have h3 := intervalIntegral.integral_add_adjacent_intervals (H.intervalIntegrable hg hC q 0 w)
      (H.intervalIntegrable hg hC q w (R q + w))
    rw [H.integral_roof_add hg hC q hw] at h3
    rw [zero_add] at h2
    rw [add_sub, ← h3, add_sub_cancel_left, ← h2]
    refine intervalIntegral.integral_congr fun h hh => ?_
    rw [uIcc_of_le (H.pos q).le] at hh
    simp only [H.flow q h w hh.1 hw]
  have hi := H.integrable_integral hg hC (a := fun _ => w) measurable_const (fun _ => hw) fun _ => le_rfl
  have hT := H.base.toMeasurePreserving
  have h4 := integral_map (μ := m) (φ := T) (f := fun q => ∫ h in (0 : ℝ)..w, g (Φ (q, h)))
    hT.aemeasurable (H.measurable_integral hg (a := fun _ => w) measurable_const fun _ => hw).aestronglyMeasurable
  rw [hT.map_eq] at h4
  have hi' : Integrable (fun q => ∫ h in (0 : ℝ)..w, g (Φ (T q, h))) m := hT.integrable_comp_of_integrable hi
  have hi2 : Integrable (fun q => (∫ h in (0 : ℝ)..w, g (Φ (T q, h))) - ∫ h in (0 : ℝ)..w, g (Φ (q, h))) m := hi'.sub hi
  have h5 : ∫ q, ((∫ h in (0 : ℝ)..w, g (Φ (T q, h))) - ∫ h in (0 : ℝ)..w, g (Φ (q, h))) ∂m = 0 := by
    rw [integral_sub hi' hi, ← h4, sub_self]
  simp only [h1]
  rw [MeasureTheory.integral_add (H.integrable_integral hg hC H.mR (fun q => (H.pos q).le) H.le) hi2, h5, add_zero]

omit [IsProbabilityMeasure m] in
/-- The time at which the curve has passed `n` roofs. -/
lemma integral_sum (n : ℕ) (q : Ω) :
    ∫ h in (0 : ℝ)..∑ i ∈ Finset.range n, R (T^[i] q), g (Φ (q, h))
      = ∑ i ∈ Finset.range n, ∫ h in (0 : ℝ)..R (T^[i] q), g (Φ (T^[i] q, h)) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', add_comm, Function.iterate_zero, id,
      H.integral_roof_add hg hC q (Finset.sum_nonneg fun i _ => (H.pos _).le), add_comm]
    simp only [Function.iterate_succ_apply]
    rw [ih (T q)]

/-- **Time averages along almost every curve.** -/
theorem ae_tendsto : ∀ᵐ q ∂m, Tendsto (fun t : ℝ => t⁻¹ * ∫ h in (0 : ℝ)..t, g (Φ (q, h))) atTop
    (𝓝 (∫ x, g x ∂(occupation m R Φ))) := by
  have hJi := H.integrable_integral hg hC H.mR (fun q => (H.pos q).le) H.le
  set M := ∫ q, R q ∂m with hM
  have hM0 : 0 < M := H.mean_pos
  set c := ∫ x, g x ∂(occupation m R Φ) with hc
  have hcM : ∫ q, (∫ h in (0 : ℝ)..R q, g (Φ (q, h))) ∂m = c * M := by
    rw [hc, H.integral_occupation hg hC, ← hM]; field_simp
  filter_upwards [AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic H.base H.integrable_roof,
    AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic H.base hJi] with q h1 h2
  rw [hcM] at h2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Φ (q, 0)))
  have hB : 0 < B := (H.pos q).trans_le (H.le q)
  set s : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, R (T^[i] q) with hs
  have h3 : ∀ n, birkhoffAverage ℝ T R n q = (n : ℝ)⁻¹ * s n := fun n => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hs]
  have h4 : ∀ n, birkhoffAverage ℝ T (fun q => ∫ h in (0 : ℝ)..R q, g (Φ (q, h))) n q
      = (n : ℝ)⁻¹ * ∫ h in (0 : ℝ)..s n, g (Φ (q, h)) := fun n => by
    rw [hs, H.integral_sum hg hC]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  simp only [h3] at h1
  simp only [h4] at h2
  have h5 := h2.sub (h1.const_mul c)
  rw [sub_self] at h5
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 h1 (M / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 h5 (ε * M / 4) (by positivity)
  set N := max (max N₁ N₂) 1 with hN
  have hlow : ∀ n, N ≤ n → M / 2 * n ≤ s n := fun n hn => by
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have h6 := (abs_lt.1 (by simpa only [Real.dist_eq] using hN₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn))).1
    have h7 : M / 2 ≤ (n : ℝ)⁻¹ * s n := by linarith
    rwa [inv_mul_eq_div, le_div_iff₀ hn1] at h7
  have herr : ∀ n, N ≤ n → |(∫ h in (0 : ℝ)..s n, g (Φ (q, h))) - c * s n| ≤ ε * M / 4 * n := fun n hn => by
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have h6 := hN₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
    rw [Real.dist_eq, sub_zero] at h6
    have h7 : (n : ℝ)⁻¹ * (∫ h in (0 : ℝ)..s n, g (Φ (q, h))) - c * ((n : ℝ)⁻¹ * s n)
        = (n : ℝ)⁻¹ * ((∫ h in (0 : ℝ)..s n, g (Φ (q, h))) - c * s n) := by ring
    rw [h7, abs_mul, abs_inv, abs_of_pos hn1, inv_mul_eq_div, div_lt_iff₀ hn1] at h6
    exact h6.le
  have hsB : ∀ n, s n ≤ n * B := fun n => by
    refine (Finset.sum_le_card_nsmul _ _ B fun i _ => H.le _).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
  refine ⟨max ((N + 1) * B) (4 * (C + |c|) * B / ε + 1), fun t ht => ?_⟩
  have ht1 := (le_max_left _ _).trans ht
  have ht2 := (le_max_right _ _).trans ht
  have hq : 0 ≤ 4 * (C + |c|) * B / ε := by positivity
  have ht0 : 0 < t := by linarith
  -- the number of complete roofs
  have hex : ∃ n, t < s n := by
    obtain ⟨j, hj⟩ := exists_nat_gt (t / (M / 2))
    refine ⟨max j N, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hj
    have h6 := hlow (max j N) (le_max_right _ _)
    have h7 : (j : ℝ) ≤ (max j N : ℕ) := by exact_mod_cast le_max_left _ _
    nlinarith
  classical
  set k := Nat.find hex with hk
  have hk1 : t < s k := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h => by
    rw [h] at hk1; simp only [hs, Finset.range_zero, Finset.sum_empty] at hk1; linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hk2 : s n ≤ t := not_lt.1 (Nat.find_min hex (by rw [← hk, hn]; exact Nat.lt_succ_self n))
  rw [hn] at hk1
  have hsn : s n.succ = s n + R (T^[n] q) := Finset.sum_range_succ _ _
  have hnN : N ≤ n := by
    have h6 := hk1.trans_le (hsB n.succ)
    have h7 : (N + 1) * B < (n.succ : ℝ) * B := ht1.trans_lt h6
    have h8 := lt_of_mul_lt_mul_right h7 hB.le
    have h9 : N + 1 < n.succ := by exact_mod_cast h8
    omega
  have h6 := H.intervalIntegrable hg hC q
  have h7 := intervalIntegral.integral_add_adjacent_intervals (h6 0 (s n)) (h6 (s n) t)
  have h8 := abs_curve_le (k := fun h => g (Φ (q, h))) (fun _ => hC _) hk2
  have h9 := herr n hnN
  have h10 := hlow n hnN
  have h11 : t - s n ≤ B := by have := H.le (T^[n] q); linarith
  have h12 : |(∫ h in (0 : ℝ)..t, g (Φ (q, h))) - c * t| ≤ (C + |c|) * B + ε * M / 4 * n := by
    have e : (∫ h in (0 : ℝ)..t, g (Φ (q, h))) - c * t = (∫ h in s n..t, g (Φ (q, h))) + -(c * (t - s n))
        + ((∫ h in (0 : ℝ)..s n, g (Φ (q, h))) - c * s n) := by rw [← h7]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) h9)
    rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hk2), add_mul]
    exact add_le_add (h8.trans (mul_le_mul_of_nonneg_left h11 hC0)) (mul_le_mul_of_nonneg_left h11 (abs_nonneg c))
  have h13 : (C + |c|) * B < ε / 4 * t := by
    have h14 : 4 * (C + |c|) * B / ε < t := by linarith
    rw [div_lt_iff₀ hε] at h14; linarith
  have h15 : ε * M / 4 * n ≤ ε / 2 * t := by
    have : ε / 2 * (M / 2 * n) ≤ ε / 2 * t := mul_le_mul_of_nonneg_left (h10.trans hk2) (by positivity)
    linarith
  have e : t⁻¹ * (∫ h in (0 : ℝ)..t, g (Φ (q, h))) - c = t⁻¹ * ((∫ h in (0 : ℝ)..t, g (Φ (q, h))) - c * t) := by
    field_simp
  rw [Real.dist_eq, e, abs_mul, abs_inv, abs_of_pos ht0, inv_mul_eq_div, div_lt_iff₀ ht0]
  have : 0 < ε * t := by positivity
  linarith

omit hg hC in
/-- **Ergodicity of one time.** It suffices that every bounded function on the base that is
multiplied by `e^{2πinR/L}` under the base map, for some `n ≠ 0`, vanishes almost everywhere. -/
theorem ergodic {L : ℝ} (hL : 0 < L)
    (hrig : ∀ n : ℤ, n ≠ 0 → ∀ G : Ω → ℂ, Measurable G → (∀ q, ‖G q‖ ≤ L) →
      (∀ q, G (T q) = Complex.exp (2 * Real.pi * Complex.I * n * R q / L) * G q) → ∀ᵐ q ∂m, G q = 0) :
    Ergodic (S L) (occupation m R Φ) := by
  have hP := H.isProbabilityMeasure
  refine Ergodic.of_preimage_eq (H.measurePreserving hL.le) fun A hA hAinv => ?_
  set g : X → ℝ := A.indicator fun _ => 1 with hgd
  have hg : Measurable g := measurable_const.indicator hA
  have hC : ∀ x, |g x| ≤ 1 := fun x => by simp only [hgd, indicator]; split_ifs <;> simp
  have hgL : ∀ q u, 0 ≤ u → g (Φ (q, u + L)) = g (Φ (q, u)) := fun q u hu => by
    rw [← H.flow q u L hu hL.le]
    have h1 : S L (Φ (q, u)) ∈ A ↔ Φ (q, u) ∈ A := by rw [← mem_preimage, hAinv]
    simp only [hgd]
    by_cases h2 : Φ (q, u) ∈ A
    · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.1 h3)]
  set k : Ω × ℝ → ℂ := fun r => (g (Φ r) : ℂ) with hk
  have hkm : Measurable k := Complex.measurable_ofReal.comp (hg.comp H.mΦ)
  have hk01 : ∀ r, k r = 0 ∨ k r = 1 := fun r => by simp only [hk, hgd, indicator]; split_ifs <;> simp
  have hz : ∀ᵐ q ∂m, ∀ n : ℤ, n ≠ 0 → coeff L n (fun u => k (q, u)) = 0 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : n = 0
    · exact Eventually.of_forall fun x hx => absurd hn hx
    refine (hrig n hn _ (measurable_coeff hL n hkm) (fun q => norm_coeff_le hL n fun u => ?_) fun q => ?_).mono
      fun q hq _ => hq
    · rcases hk01 (q, u) with h | h <;> simp [h]
    · rw [← coeff_translate hL n (k := fun u => k (q, u)) (fun u hu => by simp only [hk, hgL q u hu]) (H.pos q).le]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hL.le] at hu
      simp only [hk, H.step q u hu.1]
  obtain ⟨q, h1, h2⟩ := (hz.and (H.ae_tendsto hg hC)).exists
  have h3 : coeff L 0 (fun u => k (q, u)) = 0 ∨ coeff L 0 (fun u => k (q, u)) = L := zero_or_one_of_coeff hL (hkm.comp (measurable_const.prodMk measurable_id)) (fun u => hk01 (q, u)) h1
  set F := ∫ u in (0 : ℝ)..L, g (Φ (q, u)) with hF
  have h4 : coeff L 0 (fun u => k (q, u)) = F := by rw [coeff_zero, hF, ← intervalIntegral.integral_ofReal]
  -- complete periods
  have hint := H.intervalIntegrable hg hC q
  have hper : ∀ j : ℕ, ∀ u, 0 ≤ u → g (Φ (q, u + j * L)) = g (Φ (q, u)) := by
    intro j
    induction j with
    | zero => intro u _; simp
    | succ j ih =>
      intro u hu
      have e : u + ((j + 1 : ℕ) : ℝ) * L = (u + j * L) + L := by push_cast; ring
      rw [e, hgL q _ (by positivity), ih u hu]
  have h5 : ∀ j : ℕ, ∫ u in (0 : ℝ)..(j * L : ℝ), g (Φ (q, u)) = j * F := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : ((j + 1 : ℕ) : ℝ) * L = L + j * L := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (j * L)) (hint (j * L) (L + j * L)), ih]
      have h6 := intervalIntegral.integral_comp_add_right (a := 0) (b := L) (fun h => g (Φ (q, h))) (j * L)
      rw [zero_add] at h6
      rw [← h6]
      have h7 : ∫ u in (0 : ℝ)..L, g (Φ (q, u + j * L)) = F := intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le hL.le] at hu; exact hper j u hu.1
      rw [h7]; push_cast; ring
  have h6 : (occupation m R Φ).real A = F / L := by
    have h7 : Tendsto (fun j : ℕ => (j * L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hL
    have h8 := h2.comp h7
    rw [hgd, integral_indicator_const _ hA, smul_eq_mul, mul_one] at h8
    refine tendsto_nhds_unique h8 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    simp only [Function.comp_apply]
    rw [← hgd, h5]; field_simp
  rw [h4] at h3
  refine eventuallyConst_pred.2 ?_
  rcases h3 with h3 | h3
  · right
    have h7 : F = 0 := by exact_mod_cast h3
    rw [h7, zero_div] at h6
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h6)
  · left
    have h7 : F = L := by exact_mod_cast h3
    rw [h7, div_self hL.ne', measureReal_def] at h6
    exact (mem_ae_iff_prob_eq_one hA).2 ((ENNReal.toReal_eq_one_iff _).1 h6)

end Suspension

end NormalityBeyondPisot
