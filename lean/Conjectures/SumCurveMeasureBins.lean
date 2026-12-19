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
theorem Based.sum (h : Based μ 1) : Based (μ ∗ μ) 2 := by
  rw [Based,Measure.conv]
  apply (ae_map_iff (by fun_prop) (p:=fun x : ℝ => x ∈ Set.Ico 0 2) measurableSet_Ico).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
  exact ⟨add_nonneg hx.1 hy.1,by
    change p.1+p.2 < 2
    linarith [show p.1 < 1 from hx.2,show p.2 < 1 from hy.2]⟩

theorem Based.of_le {b : ℝ≥0∞} (h : Based μ c) (he : ν ≤ b • μ) : Based ν c := by
  apply Eventually.filter_mono (ae_mono he)
  rw [ae_iff,Measure.smul_apply,smul_eq_mul,show μ {x | x ∉ Set.Ico 0 c} = 0 from
    ae_iff.mp h,mul_zero]

theorem Based.profile (h : Based μ k) (hn : 0 < n) : Profile (k*n) (bins n μ) := by
  refine ⟨fun _ => measureReal_nonneg,fun i hi => ?_⟩
  have he : μ (cell n i) = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← measure_empty (μ:=μ)]
    apply measure_mono_ae
    filter_upwards [h] with x hx
    intro hc
    have hh := ((cell_spec hn).mp hc).1
    have hu : (k:ℝ)*n ≤ i := by exact_mod_cast hi
    have hv := mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (n:ℝ))
    exfalso
    linarith
  simp [bins,Measure.real,he]

theorem Based.total [IsFiniteMeasure μ] (h : Based μ k) (hn : 0 < n) :
    Rohrbach.total (k*n) (bins n μ) = μ.real Set.univ := by
  rw [Rohrbach.total]
  simp only [bins]
  rw [← measureReal_biUnion_finset (cell_disjoint hn ↑(range (k*n))) (fun i _ => cell_measurable n i)]
  apply measureReal_congr
  filter_upwards [h] with x hx
  have hl := locate hn hx.1
  have hi : ⌊n*x⌋₊ < k*n := by
    have hm := ((cell_spec hn).mp hl).1.trans_lt
      (mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (n:ℝ)))
    rw [mul_comm (n:ℝ) (k:ℝ)] at hm
    exact_mod_cast hm
  exact propext ⟨fun _ => trivial,fun _ => Set.mem_iUnion₂.mpr ⟨_,mem_range.mpr hi,hl⟩⟩

theorem ContinuousLaw.discrete (h : ContinuousLaw μ) (hn : 0 < n) : Law n (bins n μ) := by
  have := h.prob
  refine ⟨by simpa using Based.profile (μ:=μ) (k:=1) (by simpa using h.support) hn,hn,?_⟩
  simpa [Measure.real] using Based.total (k:=1) (μ:=μ) (by simpa using h.support) hn

end
end SumCurve
