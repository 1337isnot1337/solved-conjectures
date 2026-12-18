import Conjectures.SumCurveMeasureProduct

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def uniform (n : ℕ) : Measure ℝ := (n:ℝ≥0∞) • volume.restrict (cell n 0)

theorem uniform_prob (hn : 0 < n) : IsProbabilityMeasure (uniform n) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,volume_cell,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_one_div_cancel (by positivity),ENNReal.ofReal_one]

theorem uniform_ac (n : ℕ) : uniform n ≪ volume := by
  intro S h
  rw [uniform,Measure.smul_apply,Measure.restrict_apply' (cell_measurable _ _),
    measure_mono_null Set.inter_subset_left h,smul_zero]

theorem uniform_shift (hn : 0 < n) (i : ℕ) :
    Measure.dirac ((i:ℝ)/n) ∗ uniform n = (n:ℝ≥0∞) • volume.restrict (cell n i) := by
  have := uniform_prob hn
  let f (x : ℝ) := (i:ℝ)/n+x
  have hf : Measurable f := by unfold f;fun_prop
  have hi : f ⁻¹' cell n i = cell n 0 := by
    ext x
    rw [Set.mem_preimage,cell_spec hn,cell_spec hn]
    unfold f
    rw [mul_add,mul_div_cancel₀ _ (by positivity),Nat.cast_zero]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have he : Measure.map f volume = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  rw [Measure.dirac_conv]
  ext S hs
  change (Measure.map f (uniform n)) S = _
  rw [Measure.map_apply hf hs,uniform,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hf hs),Measure.restrict_apply hs,← hi,← Set.preimage_inter,
    ← Measure.map_apply hf (hs.inter (cell_measurable n i)),he]

theorem conv_volume (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume : Measure ℝ) ∗ μ = volume := by
  rw [Measure.conv_comm]
  ext S hs
  rw [← lintegral_indicator_one hs,Measure.lintegral_conv (by measurability)]
  have he (x : ℝ) : ∫⁻ y, S.indicator (1 : ℝ → ℝ≥0∞) (x+y) = volume S := by
    change ∫⁻ y, S.indicator 1 ((fun t => x+t) y) = _
    simp only [← Set.indicator_comp_right,Pi.one_comp]
    rw [lintegral_indicator_one (hs.preimage (by fun_prop)),
      ← Measure.map_apply (by fun_prop) hs,Measure.IsAddLeftInvariant.map_add_left_eq_self]
  simp [he]

end
end SumCurve
