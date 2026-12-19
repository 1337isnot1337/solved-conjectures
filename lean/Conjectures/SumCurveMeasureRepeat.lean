import Conjectures.SumCurveMeasureStep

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
def twice (n k : ℕ) (w : ℕ → ℝ) : Measure ℝ := step n k w ∗ uniform n

theorem twice_bound (hn : 0 < n) (k : ℕ) (hw : ∀ i, n * w i ≤ a) :
    twice n k w ≤ ENNReal.ofReal a • volume := by
  have := uniform_prob hn
  apply (conv_mono (step_bound hn k hw) (ξ:=uniform n)).trans
  rw [Measure.conv_smul_left,conv_volume]

theorem Law.bound (h : Law n w) (ha : Caps n w a) :
    ∃ μ : Measure ℝ, ContinuousLaw μ ∧ μ ∗ μ ≤ ENNReal.ofReal a • volume := by
  have := uniform_prob h.length
  refine ⟨step n n w,h.as_measure,?_⟩
  rw [step,h.toProfile.expand]
  exact twice_bound h.length (2*n) ha

theorem mass_conv (μ ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (μ ∗ ν) Set.univ = μ Set.univ := by
  rw [Measure.conv,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,
    ← Set.univ_prod_univ,Measure.prod_prod]
  simp

theorem twice_mass (hn : 0 < n) (k : ℕ) (hw : ∀ i, 0 ≤ w i) :
    (twice n k w).real Set.univ = total k w := by
  have := uniform_prob hn
  rw [Measure.real,twice,step,mass_conv,mass_conv,spikes_mass hw,
    ENNReal.toReal_ofReal (show 0 ≤ total k w from sum_nonneg fun _ _ => hw _)]

theorem twice_le (hn : 0 < n) (k : ℕ) (ha : 0 ≤ a) (he : ∀ i, w i ≤ a * f i) :
    twice n k w ≤ ENNReal.ofReal a • twice n k f := by
  have := uniform_prob hn
  have hh := spikes_mono n k (f:=times a f) (w:=w) he
  rw [spikes_scale n k f ha] at hh
  unfold twice step
  rw [← Measure.conv_smul_left,← Measure.conv_smul_left]
  exact conv_mono (conv_mono hh)

end
end SumCurve
