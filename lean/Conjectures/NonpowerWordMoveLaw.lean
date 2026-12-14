import Conjectures.NonpowerWordUnitMoves

/-! Construct the actual one-step law. Draw an independent uniform
fraction and weight each ordered pair of ranks by the product of its
masses. On the unit face these countably many measures add up to one. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

abbrev RankSpace := ℕ → ℝ

def movePoint (p : ℕ × ℕ) (z : RankSpace × ℝ) :=
  if p.1 = p.2 then rankSplit p.1 z.1 z.2 else rankMerge p.1 p.2 z.1

def pairWeight (p : ℕ × ℕ) (z : RankSpace × ℝ) := ENNReal.ofReal (z.1 p.1 * z.1 p.2)

def pairLaw (μ : Measure RankSpace) (p : ℕ × ℕ) :=
  ((μ.prod unitUniform).withDensity (pairWeight p)).map (movePoint p)

def nextLaw (μ : Measure RankSpace) := Measure.sum (pairLaw μ)

theorem continuous_movePoint (p : ℕ × ℕ) : Continuous (movePoint p) := by
  unfold movePoint
  by_cases he : p.1 = p.2
  · simp only [ite_eq_left he]
    exact continuous_split continuous_fst continuous_snd _
  simp only [ite_eq_right he]
  exact (continuous_merge _ _).comp continuous_fst

theorem measurable_pairWeight (p : ℕ × ℕ) : Measurable (pairWeight p) :=
  ((((continuous_apply p.1).comp continuous_fst).mul
    ((continuous_apply p.2).comp continuous_fst)).measurable).ennreal_ofReal

theorem pair_total {z : RankSpace × ℝ} (h : massPartition z.1) :
    ∑' p, pairWeight p z = 1 := by
  have hs : (∑' i, ENNReal.ofReal (z.1 i)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg h.1 h.2.2.summable,h.2.2.tsum_eq,ENNReal.ofReal_one]
  have he (p : ℕ × ℕ) : pairWeight p z =
      ENNReal.ofReal (z.1 p.1) * ENNReal.ofReal (z.1 p.2) :=
    ENNReal.ofReal_mul (h.1 _)
  simp only [he]
  rw [ENNReal.tsum_prod (f := fun i j => ENNReal.ofReal (z.1 i) * ENNReal.ofReal (z.1 j))]
  simp only [ENNReal.tsum_mul_left,hs,mul_one]

variable {μ : Measure RankSpace}

theorem nextLaw_unit (hm : ∀ᵐ x ∂μ, massPartition x) :
    ∀ᵐ x ∂nextLaw μ, massPartition x := by
  apply Measure.ae_sum_iff.mpr
  intro p
  apply (ae_map_iff (continuous_movePoint p).measurable.aemeasurable
    measurable_massPartition).mpr
  apply Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
    Measure.quasiMeasurePreserving_snd.ae unit_interval] with z hz hu
  rw [movePoint]
  split
  · exact split_unit hz _ (Set.Ico_subset_Icc_self hu)
  · rename_i hne
    exact merge_unit hz hne

theorem nextLaw_probability [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, massPartition x) :
    IsProbabilityMeasure (nextLaw μ) := by
  constructor
  rw [nextLaw,Measure.sum_apply _ MeasurableSet.univ]
  have he (p : ℕ × ℕ) : pairLaw μ p Set.univ =
      ∫⁻ z, pairWeight p z ∂(μ.prod unitUniform) := by
    rw [pairLaw,Measure.map_apply (continuous_movePoint p).measurable MeasurableSet.univ,
      Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp only [he]
  rw [← lintegral_tsum (fun p => (measurable_pairWeight p).aemeasurable)]
  have ht : ∀ᵐ z ∂(μ.prod unitUniform), ∑' p, pairWeight p z = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hm).mono fun _ hz => pair_total hz
  rw [lintegral_congr_ae ht,lintegral_const,measure_univ,mul_one]

end
end FerayNonpower
