import Conjectures.NonpowerWordStickSplice

/-! Joining two adjacent birth pieces replaces a single uniform draw
by an absolutely continuous draw. No explicit density is needed.
All locations use the same pair of reference measures. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

def joinedFraction (z : ℝ × ℝ) := (1 - z.1) * z.2 + z.1

theorem measurable_joined : Measurable joinedFraction :=
  ((measurable_const.sub measurable_fst).mul measurable_snd).add measurable_fst

def joinedLaw := (unitUniform.prod unitUniform).map joinedFraction

theorem joined_null {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) {s : Set ℝ}
    (hs : unitUniform s = 0) : unitUniform {b | joinedFraction (a,b) ∈ s} = 0 := by
  rw [unitUniform,Measure.restrict_apply' measurableSet_Icc] at hs ⊢
  have hz := Real.volume_preimage_mul_left (sub_pos.mpr ha.2).ne'
    ((fun t : ℝ => t+a) ⁻¹' (s ∩ Set.Icc 0 1))
  rw [measure_preimage_add_right,hs,mul_zero] at hz
  apply measure_mono_null _ hz
  rintro b ⟨hb,hb'⟩
  refine ⟨hb,add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) hb'.1) ha.1,?_⟩
  exact (add_le_add_left (mul_le_of_le_one_right (sub_nonneg.mpr ha.2.le) hb'.2) _).trans_eq
    (sub_add_cancel _ _)

theorem joined_ac : joinedLaw ≪ unitUniform := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [joinedLaw,Measure.map_apply measurable_joined hs,
    Measure.prod_apply (measurable_joined hs)]
  trans ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂unitUniform
  · exact lintegral_congr_ae (unit_interval.mono fun a ha => joined_null ha hz)
  exact lintegral_zero

theorem joined_small {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ s, (unitUniform.prod fractionLaw) s < δ →
      (joinedLaw.prod fractionLaw) s ≤ ε := by
  have : IsProbabilityMeasure joinedLaw :=
    ⟨by rw [joinedLaw,Measure.map_apply measurable_joined MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have hac : joinedLaw.prod fractionLaw ≪ unitUniform.prod fractionLaw :=
    joined_ac.prod Measure.AbsolutelyContinuous.rfl
  have hf := (Measure.lintegral_rnDeriv_le (μ := joinedLaw.prod fractionLaw)
    (ν := unitUniform.prod fractionLaw)).trans_lt (measure_lt_top _ _)
  obtain ⟨δ,hδ,h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf.ne he.ne'
  exact ⟨δ,hδ,fun s hs => (Measure.setLIntegral_rnDeriv hac s).symm.le.trans (h s hs).le⟩

end
end FerayNonpower
