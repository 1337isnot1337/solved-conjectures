import Conjectures.JointWordDissipation

/-! An observable of the other coordinates can tilt a fixed marginal.
Invariance of that tilt under two steps forces factorization, since
the two-step law on partitions of mass one is unique. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → RankSpace} {w : Ω → ℝ}

def corr (μ : Measure Ω) (Y : Ω → RankSpace) (w : Ω → ℝ) (F : RankTest) :=
  ∫ z, w z * F (Y z) ∂μ

theorem tilt_mass (hY : Measurable Y) (hm : ∀ᵐ z ∂μ, massPartition (Y z))
    (hw : Measurable w) (hi : Integrable w μ) (hp : 0 ≤ᵐ[μ] w) (hz : (∫ z, w z ∂μ) ≠ 0) :
    ∃ ν : ProbabilityMeasure RankSpace, (∀ᵐ x ∂(ν : Measure RankSpace), massPartition x) ∧
      ∀ F : RankTest, (∫ x, F x ∂(ν : Measure RankSpace)) =
        corr μ Y w F / (∫ z, w z ∂μ) := by
  let m := ∫ z, w z ∂μ
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hp
  let d := fun z => w z / m
  have hd : Measurable d := hw.div_const m
  have hd' : 0 ≤ᵐ[μ] d := hp.mono fun z h => div_nonneg h hm0
  let D := fun z => ENNReal.ofReal (d z)
  let ν := (μ.withDensity D).map Y
  have hv : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl,Measure.map_apply hY MeasurableSet.univ,Set.preimage_univ,
      withDensity_apply D MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ z, ENNReal.ofReal (w z / m) ∂μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const m) hd',integral_div]
    exact (congrArg ENNReal.ofReal (div_self hz)).trans ENNReal.ofReal_one
  refine ⟨⟨ν,hv⟩,?_,?_⟩
  · change ∀ᵐ x ∂(μ.withDensity D).map Y, massPartition x
    rw [ae_map_iff hY.aemeasurable measurable_massPartition]
    exact (withDensity_absolutelyContinuous μ D) (ae_iff.mp hm)
  intro F
  change (∫ x, F x ∂(μ.withDensity D).map Y) = _
  rw [integral_map hY.aemeasurable F.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),corr,← integral_div]
  apply integral_congr_ae
  filter_upwards [hd'] with z h
  rw [ENNReal.toReal_ofReal h, smul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

theorem factor_of_invariant_tilt (hY : Measurable Y)
    (hm : ∀ᵐ z ∂μ, massPartition (Y z)) (hw : Measurable w)
    (hi : Integrable w μ) (hp : 0 ≤ᵐ[μ] w)
    (hs : ∀ F : RankTest, corr μ Y w (splitMerge^[2] F) = corr μ Y w F)
    (F : RankTest) :
    corr μ Y w F = (∫ z, w z ∂μ) * stickMean F := by
  by_cases hz : (∫ z, w z ∂μ) = 0
  · rw [hz,zero_mul,corr,← integral_zero Ω ℝ]
    refine integral_congr_ae ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz] with z h
    exact (congrArg (fun t => t * F (Y z)) h).trans (zero_mul _)
  obtain ⟨ν,hν,hc⟩ := tilt_mass hY hm hw hi hp hz
  have h2 : InvariantPower ν 2 := by
    intro G
    rw [hc,hc,hs]
  have he := all_periods_unique (by decide : 0 < 2) ν hν h2 F
  rw [hc,← reference_law F] at he
  rw [mul_comm]
  exact (div_eq_iff hz).mp he


end
end FerayNonpower.Joint
