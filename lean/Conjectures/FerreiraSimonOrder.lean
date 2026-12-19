import Conjectures.FerreiraSimonTests
import Conjectures.FerreiraSimonStochastic

/-!
# Ferreira–Simon stochastic order

Remark 7(b), arXiv:2512.04940v1. The law of each positive stable variable
is specified by its Laplace transform. The proof compares the actual tail
probabilities on arbitrary pairs of such laws. Continuous increasing ramps
vanish at the threshold, so no regularity of the distribution function or
assumption about atoms is needed.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace Conjectures.FerreiraSimonStochastic

private def ramp (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (n * (x - Real.exp (-1))))

private theorem ramp_mono (n : ℕ) : Monotone (ramp n) := by
  intro x y h
  unfold ramp
  gcongr

private theorem ramp_zero (n : ℕ) (x : ℝ) (h : x ≤ Real.exp (-1)) :
    ramp n x = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr h)))

private theorem ramp_cont (n : ℕ) : Continuous (ramp n) := by
  unfold ramp
  fun_prop

private theorem ramp_limit (x : ℝ) : Tendsto (fun n => ramp n x) atTop
    (𝓝 (if Real.exp (-1) < x then (1 : ℝ) else 0)) := by
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (x - Real.exp (-1))))] with n hn
    have hh : 1 ≤ (n : ℝ) * (x - Real.exp (-1)) := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    simp [ramp, min_eq_left hh]
  · simpa only [ramp_zero _ _ (not_lt.mp h)] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))

private theorem tail_iff {a u z : ℝ} (ha : 0 < a) (ha' : a < 1) (hu : 0 < u) (hz : 0 < z) :
    Real.exp (-1) < project a u z ↔ u < z ^ (-a) / Real.Gamma (1 - a) := by
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr ha')
  have hs := scale_pos ha' hu
  rw [project, Real.exp_lt_exp, neg_lt_neg_iff,
      ← Real.rpow_lt_rpow_iff (mul_pos hs hz).le zero_le_one ha,
      Real.one_rpow, Real.mul_rpow hs.le hz.le, scale,
      Real.rpow_inv_rpow (mul_pos hu hg).le ha.ne', lt_div_iff₀ hg,
      Real.rpow_neg hz.le, ← one_div, lt_div_iff₀ (by positivity)]

variable {a b u : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem tail_limit (ha : 0 < a) (ha' : a < 1) (hu : 0 < u) (hμ : PositiveStable a μ) :
    Tendsto (fun n => ∫ z, ramp n (project a u z) ∂μ) atTop
      (𝓝 (μ.real {z | u < z ^ (-a) / Real.Gamma (1 - a)})) := by
  have hm : MeasurableSet {z : ℝ | u < z ^ (-a) / Real.Gamma (1 - a)} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator_one hm]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
  · exact fun n => ((ramp_cont n).comp (project_cont a u)).aestronglyMeasurable
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · filter_upwards [hμ.1] with z hz
    simpa only [Set.indicator, mem_ofPred_eq, Pi.one_apply, tail_iff ha ha' hu hz] using
      ramp_limit (project a u z)

/-- Usual stochastic decrease of the normalized inverse stable variables,
for all positive parameters in the source interval and all real thresholds. -/
theorem stochastic_order (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hμ : PositiveStable a μ) (hν : PositiveStable b ν) (u : ℝ) :
    ν {z | u < z ^ (-b) / Real.Gamma (1 - b)} ≤
      μ {z | u < z ^ (-a) / Real.Gamma (1 - a)} := by
  rcases lt_or_ge 0 u with hu | hu
  · have h := le_of_tendsto_of_tendsto
      (tail_limit (ha.trans hab) hb hu hν)
      (tail_limit ha (hab.trans hb) hu hμ)
      (Eventually.of_forall fun n => test_comparison ha hab hb hu hμ hν
        (ramp_cont n) (ramp_mono n) (ramp_zero n))
    simpa using ENNReal.ofReal_le_ofReal h
  · calc
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = μ univ := by simp
      _ = _ := by
        apply measure_congr
        filter_upwards [hμ.1] with z hz
        have hp := hu.trans_lt (div_pos (Real.rpow_pos_of_pos hz (-a))
          (Real.Gamma_pos_of_pos (sub_pos.mpr (hab.trans hb))))
        simp [hp]

/-- Equivalently, every tail probability is antitone on the open unit interval. -/
theorem inverse_stable_antitone (law : ℝ → Measure ℝ)
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, IsProbabilityMeasure (law a) ∧ PositiveStable a (law a))
    (u : ℝ) :
    AntitoneOn (fun a => law a {z | u < z ^ (-a) / Real.Gamma (1 - a)}) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let := (h a ha).1
    let := (h b hb).1
    exact stochastic_order ha.1 hlt hb.2 (h a ha).2 (h b hb).2 u

end Conjectures.FerreiraSimonStochastic
