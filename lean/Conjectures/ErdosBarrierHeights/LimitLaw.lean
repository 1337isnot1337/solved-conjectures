module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The standard Gumbel law and its product with the exponential law

`gumbelLaw` has density `exp (-x - exp (-x))`, and `gumbelLaw_Iic` shows that its distribution
function is `exp (-exp (-x))`. `lintegral_le_gumbel_exp` bounds the joint density of `(G, E)`.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- The standard Gumbel law on the line. -/
noncomputable def gumbelLaw : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-x - Real.exp (-x)))

theorem gumbel_hasDerivAt (x : ℝ) :
    HasDerivAt (fun x => Real.exp (-Real.exp (-x))) (Real.exp (-x - Real.exp (-x))) x := by
  have h := ((hasDerivAt_neg x).exp.neg).exp
  convert h using 1
  rw [sub_eq_add_neg, Real.exp_add]
  simp only [Pi.neg_apply]
  ring

theorem gumbelLaw_Iic (x : ℝ) :
    gumbelLaw (Iic x) = ENNReal.ofReal (Real.exp (-Real.exp (-x))) := by
  have hbot : Tendsto (fun x : ℝ => Real.exp (-Real.exp (-x))) atBot (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have hc : Continuous fun x : ℝ => Real.exp (-x - Real.exp (-x)) := by fun_prop
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x - Real.exp (-x))) (Iic x) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (l := atBot) (a := id)
      (Real.exp (-Real.exp (-x)) - 0) x
      (fun i => (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    refine (hbot.const_sub _).congr fun i => ?_
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), id]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => gumbel_hasDerivAt y)
      (hc.intervalIntegrable _ _)).symm
  rw [gumbelLaw, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => (Real.exp_pos _).le),
    integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => gumbel_hasDerivAt y) hint hbot, sub_zero]

instance : IsProbabilityMeasure gumbelLaw := by
  constructor
  have h1 := tendsto_measure_Iic_atTop gumbelLaw
  have h2 : Tendsto (fun x : ℝ => gumbelLaw (Iic x)) atTop (𝓝 1) := by
    simp_rw [gumbelLaw_Iic]
    have h3 : Tendsto (fun x : ℝ => Real.exp (-Real.exp (-x))) atTop (𝓝 1) := by
      have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero).neg
      rw [neg_zero] at h4
      have h5 := (Real.continuous_exp.tendsto 0).comp h4
      rwa [Real.exp_zero] at h5
    simpa using ENNReal.tendsto_ofReal h3
  exact tendsto_nhds_unique h1 h2

/-- The mean-one exponential law. -/
noncomputable def expLaw : Measure ℝ := expMeasure 1

instance : IsProbabilityMeasure expLaw := isProbabilityMeasure_expMeasure one_pos

/-- `P(E > s) = exp (-s)` for `s ≥ 0`. -/
theorem expLaw_Ioi {s : ℝ} (hs : 0 ≤ s) : expLaw (Ioi s) = ENNReal.ofReal (Real.exp (-s)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := cdf_expMeasure_eq one_pos s
  rw [cdf_eq_real, ite_eq_left hs, one_mul] at h
  have h1 : (expLaw).real (Ioi s) = Real.exp (-s) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    change 1 - (expMeasure 1).real (Iic s) = _
    rw [h]; ring
  rw [← h1, ofReal_measureReal (measure_ne_top _ _)]

theorem gumbel_exp_density (G : Set (ℝ × ℝ)) (hG : MeasurableSet G) :
    (gumbelLaw.prod expLaw) G = ∫⁻ p in G ∩ {p | 0 < p.2},
      ENNReal.ofReal (Real.exp (-(p.1 + p.2)) * Real.exp (-Real.exp (-p.1))) := by
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x - Real.exp (-x))) := by fun_prop
  have he : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have e1 : expLaw = volume.withDensity (exponentialPDF 1) := rfl
  have : SFinite (volume.withDensity (exponentialPDF 1)) := e1 ▸ inferInstance
  have e2 : gumbelLaw.prod expLaw = (volume : Measure (ℝ × ℝ)).withDensity fun p =>
      ENNReal.ofReal (Real.exp (-p.1 - Real.exp (-p.1))) * exponentialPDF 1 p.2 := by
    rw [e1, gumbelLaw, prod_withDensity hg he, ← Measure.volume_eq_prod]
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hnull : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    have : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
      have e : {p : ℝ × ℝ | p.2 = 0} = univ ×ˢ {0} := by ext p; simp
      rw [e, Measure.volume_eq_prod, Measure.prod_prod]; simp
    rw [ae_iff]
    simpa using this
  rw [e2, withDensity_apply _ hG, ← lintegral_indicator hG,
    ← lintegral_indicator (hG.inter hS)]
  refine lintegral_congr_ae ?_
  filter_upwards [hnull] with p hp
  by_cases hpG : p ∈ G
  · rw [indicator_of_mem hpG]
    by_cases h0 : 0 < p.2
    · rw [indicator_of_mem (show p ∈ G ∩ {p | 0 < p.2} from ⟨hpG, h0⟩),
        exponentialPDF_of_nonneg h0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, one_mul, one_mul,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    · rw [indicator_of_notMem (fun h => h0 h.2),
        exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.1 h0) hp), mul_zero]
  · rw [indicator_of_notMem hpG, indicator_of_notMem (fun h => hpG h.1)]

end ErdosBarrierHeights
