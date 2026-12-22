import Conjectures.SumCurveMeasureCore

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
def spikes (n k : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ range k, ENNReal.ofReal (w i) • Measure.dirac ((i:ℝ)/n)

instance spikes_finite (n k : ℕ) (w : ℕ → ℝ) : IsFiniteMeasure (spikes n k w) := by
  constructor
  rw [spikes,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

theorem finite_scaled (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal a • μ) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem spikes_mass (hw : ∀ i, 0 ≤ w i) (n k : ℕ) :
    spikes n k w Set.univ = ENNReal.ofReal (total k w) := by
  rw [spikes,Measure.finsetSum_apply,total,ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
  simp [Measure.smul_apply]

theorem Law.prob (h : Law n w) : IsProbabilityMeasure (spikes n n w) := by
  constructor
  rw [spikes_mass h.pos,h.mass,ENNReal.ofReal_one]

theorem spikes_scale (n k : ℕ) (w : ℕ → ℝ) (ha : 0 ≤ a) :
    spikes n k (times a w) = ENNReal.ofReal a • spikes n k w := by
  simp only [spikes,times,ENNReal.ofReal_mul ha,mul_smul,Finset.smul_sum]

theorem spikes_mono (n k : ℕ) (hf : ∀ i, w i ≤ f i) : spikes n k w ≤ spikes n k f := by
  intro S
  rw [spikes,spikes,Measure.finsetSum_apply,Measure.finsetSum_apply]
  exact sum_le_sum fun i _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hf i)) _

theorem spikes_conv [SFinite μ] (n k : ℕ) (w : ℕ → ℝ) :
    spikes n k w ∗ μ =
      ∑ i ∈ range k, ENNReal.ofReal (w i) • (Measure.dirac ((i:ℝ)/n) ∗ μ) := by
  induction k with
  | zero => simp [spikes,Measure.zero_conv]
  | succ k ih =>
    have := finite_scaled (Measure.dirac ((k:ℝ)/n)) (w k)
    rw [spikes,sum_range_succ,sum_range_succ,← spikes,Measure.add_conv,ih,Measure.conv_smul_left]

end
end SumCurve
