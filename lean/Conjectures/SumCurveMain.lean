import Conjectures.SumCurveMeasureCurve
import Conjectures.SumCurveDiscrete
import Conjectures.SumCurveContinuity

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

variable {ρ σ ψ : ℝ → ℝ≥0∞}
/-- Erdős 840. The constant is the infimum of the essential suprema of
the convolution squares of probability densities supported on [0,1].
The upper estimate holds for every quasi-Sidon family. The family giving
the reverse estimate is indexed by all natural numbers. -/
theorem erdos840 :
    0 < bestHeight.toReal ∧ bestHeight ≠ ⊤ ∧
    (∀ U, QuasiSidon U → limsup (freq (sizes U)) atTop ≤ Real.sqrt (2/bestHeight.toReal)) ∧
    ∃ U, QuasiSidon U ∧ Tendsto (freq (sizes U)) atTop (𝓝 (Real.sqrt (2/bestHeight.toReal))) := by
  rw [best_real]
  exact ⟨height_pos,best_finite,sharp_discrete⟩

/-- Pikhurko's Problem 11. Both repeated summands and sums greater than
the interval length are counted. The limit is the supremum of the
integrals of the clipped, scaled convolution squares on [0,2]. -/
theorem pikhurko {k : ℕ → ℕ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n:ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => (maximum n (k n):ℝ) / n) atTop (𝓝 (sSup (integralValues c))) := by
  rw [← curve_eq hc]
  exact pikhurko_discrete (k:=k) ⟨hc,hk⟩

end
end SumCurve
