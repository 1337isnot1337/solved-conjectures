import Conjectures.SumCurveMeasureHeight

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
/-- A measure below both Lebesgue measure and the scaled convolution. -/
structure Portion (μ ν : Measure ℝ) (c : ℝ) : Prop where
  finite : IsFiniteMeasure ν
  bounded : ν ≤ MeasureTheory.volume
  scale : ν ≤ ENNReal.ofReal (c^2/2) • (μ ∗ μ)

def slice (m : ℕ) (v : ℕ → ℝ) := window (m+1) (window m v)

theorem Portion.volume_le (h : Portion μ ν c) (n m s : ℕ) :
    slice m (bins n ν) s ≤ (m+1:ℝ) * (m*(1/n)) := by
  have h₀ : ν ≤ ENNReal.ofReal 1 • (volume : Measure ℝ) := by simpa using h.bounded
  have hu := window_const (by positivity) (bins_volume n zero_le_one h₀) m
  rw [slice]
  simpa only [Nat.cast_add,Nat.cast_one] using window_const (by positivity) hu (m+1) s

theorem Portion.sum_le (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (m s : ℕ) : slice m (bins n ν) s ≤
      c^2/2 * Rohrbach.square (window (m+1) (bins n μ)) s := by
  have := h.finite
  have := hu.prob
  have hp : 0 ≤ c^2/2 := by positivity
  have hh : ∀ i, window m (bins n ν) i ≤
      times (c^2/2) (window (m+1) (Rohrbach.square (bins n μ))) i := by
    intro i
    rw [bin_window hn,times]
    exact (real_domination hp h.scale _ (measure_ne_top _ _)).trans
      (mul_le_mul_of_nonneg_left (hu.window_lower hn m i) hp)
  have hv := window_comp hh (m+1) s
  rwa [window_scale,← square_window] at hv

theorem Portion.total (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (m : ℕ) : Rohrbach.total (2*(n+(m+1))) (slice m (bins n ν)) =
      (m+1:ℝ)*(m*ν.real Set.univ) := by
  have := h.finite
  have hb : Based ν (2:ℕ) := by simpa using hu.support.sum.of_le h.scale
  have hv := hb.profile hn
  rw [slice,((hv.window m).window (m+1)).total_eq (by omega), (hv.window m).window_mass,
    hv.window_mass,hb.total hn,Nat.cast_add,Nat.cast_one]

end
end SumCurve
