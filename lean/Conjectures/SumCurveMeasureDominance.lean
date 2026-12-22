import Conjectures.SumCurveMeasureCarry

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
theorem real_domination (ha : 0 ≤ a) (he : μ ≤ ENNReal.ofReal a • ν) (S : Set ℝ)
    (ht : ν S ≠ ⊤) : μ.real S ≤ a * ν.real S := by
  have hb : μ S ≤ ENNReal.ofReal a * ν S := he S
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at hl

theorem bins_volume (n : ℕ) (ha : 0 ≤ a)
    (he : μ ≤ ENNReal.ofReal a • volume) (i : ℕ) : bins n μ i ≤ a / n := by
  have hl := real_domination ha he (cell n i) (by rw [volume_cell];finiteness)
  unfold Measure.real at hl
  rw [volume_cell,ENNReal.toReal_ofReal (by positivity),
    ← mul_div_assoc,mul_one] at hl
  exact hl

theorem window_const (ha : 0 ≤ a) (hu : ∀ i, w i ≤ a) (m s : ℕ) :
    window m w s ≤ m*a := by
  have he : ∀ t ∈ range m, translate t w s ≤ a := by
    intro t _
    rw [translate]
    split
    · exact hu _
    exact ha
  simpa only [window,sum_const,card_range,nsmul_eq_mul] using sum_le_sum he

theorem window_comp (hu : ∀ i, w i ≤ f i) (m s : ℕ) :
    window m w s ≤ window m f s := by
  rw [window_clip,window_clip]
  exact sum_le_sum fun _ _ => hu _

theorem window_scale (a : ℝ) (w : ℕ → ℝ) (m s : ℕ) :
    window m (times a w) s = a * window m w s := by
  rw [window_clip,window_clip,mul_sum]
  rfl

theorem ContinuousLaw.bound (h : ContinuousLaw μ) (hn : 0 < n) (ha : 0 ≤ a)
    (he : μ ∗ μ ≤ ENNReal.ofReal a • volume) (m s : ℕ) :
    window m (Rohrbach.square (bins n μ)) s ≤ (m+1:ℝ)*(a/n) := by
  have := h.prob
  have hl := window_upper (μ:=μ) hn m s
  rw [← bin_window hn] at hl
  simpa only [Nat.cast_add,Nat.cast_one] using
    hl.trans (window_const (by positivity) (bins_volume n ha he) (m+1) (s+1))

end
end SumCurve
