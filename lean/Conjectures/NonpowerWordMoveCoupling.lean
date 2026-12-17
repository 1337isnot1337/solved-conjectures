import Conjectures.NonpowerWordPhaseDensity

/-! Keep both endpoints of a split–merge step. Tilting the law of the
input is the same as tilting the joint law in its first coordinate. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

abbrev RankPair := RankSpace × RankSpace

def endpoints (p : ℕ × ℕ) (z : RankSpace × ℝ) : RankPair := (z.1,movePoint p z)

def jointLaw (μ : Measure RankSpace) : Measure RankPair :=
  Measure.sum fun p => ((μ.prod unitUniform).withDensity (pairWeight p)).map (endpoints p)

theorem measurable_endpoints (p : ℕ × ℕ) : Measurable (endpoints p) :=
  measurable_fst.prodMk (continuous_movePoint p).measurable

variable {μ : Measure RankSpace}

theorem jointLaw_snd (μ : Measure RankSpace) : (jointLaw μ).map Prod.snd = nextLaw μ := by
  rw [jointLaw,Measure.map_sum measurable_snd.aemeasurable]
  apply congrArg Measure.sum
  funext p
  rw [Measure.map_map measurable_snd (measurable_endpoints p)]
  rfl

theorem jointLaw_fst (hm : ∀ᵐ x ∂μ, massPartition x) : (jointLaw μ).map Prod.fst = μ := by
  have he : (∑' p, pairWeight p) =ᵐ[μ.prod unitUniform] 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
    rw [ENNReal.tsum_apply]
    exact pair_total hz
  rw [jointLaw,Measure.map_sum measurable_fst.aemeasurable]
  have h (p : ℕ × ℕ) :
      (((μ.prod unitUniform).withDensity (pairWeight p)).map (endpoints p)).map Prod.fst =
      ((μ.prod unitUniform).withDensity (pairWeight p)).map Prod.fst := by
    rw [Measure.map_map measurable_fst (measurable_endpoints p)]
    rfl
  simp only [h]
  rw [← Measure.map_sum measurable_fst.aemeasurable,← withDensity_tsum measurable_pairWeight,
    withDensity_congr_ae he,withDensity_one,Measure.map_fst_prod,measure_univ,one_smul]

theorem jointLaw_probability [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, massPartition x) :
    IsProbabilityMeasure (jointLaw μ) := by
  constructor
  have he := congrArg (fun ν : Measure RankSpace => ν Set.univ) (jointLaw_fst hm)
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
    measure_univ] using he

theorem tilt_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {f : X → Y} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (ν.map f).withDensity g = (ν.withDensity (fun z => g (f z))).map f := by
  ext s hs
  rw [withDensity_apply _ hs,setLIntegral_map hs hg hf,Measure.map_apply hf hs,
    withDensity_apply _ (hf hs)]

theorem jointLaw_tilt {f : RankSpace → ℝ≥0∞} (hf : Measurable f) :
    (jointLaw μ).withDensity (fun z => f z.1) = jointLaw (μ.withDensity f) := by
  rw [jointLaw,withDensity_sum,jointLaw,prod_withDensity_left hf]
  apply congrArg Measure.sum
  funext p
  rw [tilt_map (g := fun z : RankPair => f z.1) (measurable_endpoints p) (hf.comp measurable_fst)]
  change (((μ.prod unitUniform).withDensity (pairWeight p)).withDensity
    (fun z => f z.1)).map (endpoints p) = _
  have hc : Measurable (fun z : RankSpace × ℝ => f z.1) := hf.comp measurable_fst
  rw [← withDensity_mul _ (measurable_pairWeight p) hc,mul_comm,withDensity_mul _ hc
    (measurable_pairWeight p)]

end
end FerayNonpower
