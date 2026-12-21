import Conjectures.SumCurveMeasureRows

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
variable {p : ℝ × ℝ}

theorem carry (hn : 0 < n) (hr : p ∈ row n i) (hc : p.1+p.2 ∈ cell n j) :
    i ≤ j ∧ j ≤ i+1 := by
  obtain ⟨u,v,rfl,ha,hb⟩ := row_iff.mp hr
  rw [cell_spec hn] at ha hb hc
  have h₁ : u+v < j+1 := by
    exact_mod_cast (show (u:ℝ)+v < j+1 by linarith)
  have h₂ : j < u+v+2 := by
    exact_mod_cast (show (j:ℝ) < u+v+2 by linarith)
  omega

theorem rounded_up (hn : 0 < n) (hm : p ∈ band (row n) m s) :
    p.1+p.2 ∈ band (cell n) (m+1) (s+1) := by
  obtain ⟨i,hi,hl,hr⟩ := mem_band.mp hm
  have hp : 0 ≤ p.1+p.2 := by
    obtain ⟨u,v,_,ha,hb⟩ := row_iff.mp hr
    exact add_nonneg (le_trans (by positivity) ha.1) (le_trans (by positivity) hb.1)
  have hc := locate hn hp
  have := carry hn hr hc
  exact mem_band.mpr ⟨_,by omega,by omega,hc⟩

theorem rounded_down (hn : 0 < n) (ha : 0 ≤ p.1) (hb : 0 ≤ p.2)
    (hm : p.1+p.2 ∈ band (cell n) m s) : p ∈ band (row n) (m+1) s := by
  obtain ⟨i,hi,hl,hc⟩ := mem_band.mp hm
  have hr : p ∈ row n (⌊n*p.1⌋₊+⌊n*p.2⌋₊) :=
    row_iff.mpr ⟨_,_,rfl,locate hn ha,locate hn hb⟩
  have := carry hn hr hc
  exact mem_band.mpr ⟨_,by omega,by omega,hr⟩

theorem band_sum [IsFiniteMeasure μ] (n m s : ℕ) :
    (μ ∗ μ).real (band (cell n) m s) =
      (μ.prod μ).real {p | p.1+p.2 ∈ band (cell n) m s} := by
  rw [Measure.real,Measure.real,Measure.conv,
    Measure.map_apply (by fun_prop) (band_measurable (cell_measurable n) m s)]
  rfl

theorem window_upper [IsFiniteMeasure μ] (hn : 0 < n) (m s : ℕ) :
    window m (Rohrbach.square (bins n μ)) s ≤ (μ ∗ μ).real (band (cell n) (m+1) (s+1)) := by
  rw [row_window hn,band_sum]
  exact measureReal_mono (fun _ => rounded_up hn)

theorem ContinuousLaw.window_lower (h : ContinuousLaw μ) (hn : 0 < n) (m s : ℕ) :
    (μ ∗ μ).real (band (cell n) m s) ≤ window (m+1) (Rohrbach.square (bins n μ)) s := by
  have := h.prob
  rw [row_window hn,band_sum,Measure.real,Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.support,
    Measure.quasiMeasurePreserving_snd.ae h.support] with p ha hb
  exact fun hm => rounded_down hn ha.1 hb.1 hm

end
end SumCurve
