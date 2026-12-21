import Conjectures.SumCurveMeasureDominance
import Conjectures.SumCurveSmooth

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
theorem ContinuousLaw.approx_height (h : ContinuousLaw μ) (hn : 0 < n) (hm : 0 < m)
    (ha : 0 ≤ a) (he : μ ∗ μ ≤ ENNReal.ofReal a • volume) :
    height * (m:ℝ)^2 ≤ (n+m:ℝ)*(m*((m+1:ℝ)*(a/n))) := by
  have h₁ := h.discrete hn
  have hh := h₁.toProfile.window m
  have hmass : total (n+m) (window m (bins n μ)) = m := by
    rw [h₁.toProfile.window_mass,h₁.mass,mul_one]
  have hl := hh.test (by omega) (by rw [hmass];positivity)
    (fun s => by
      rw [square_window]
      exact window_const (by positivity) (h.bound hn ha he m) m s)
  rwa [hmass,Nat.cast_add] at hl

theorem ContinuousLaw.height_le (h : ContinuousLaw μ) (ha : 0 ≤ a)
    (he : μ ∗ μ ≤ ENNReal.ofReal a • volume) : height ≤ a := by
  have ht := ((small 1).pow 2).mul_const a
  rw [one_pow,one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := h.approx_height (by positivity : 0 < m*m) hm ha he
  rw [Nat.cast_mul] at hh
  change height ≤ (1+1/(m:ℝ))^2 * a
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (m:ℝ)^2)).mp
  convert hh using 1
  field_simp

end
end SumCurve
