import Conjectures.RohrbachMeasureDiagonal
import Conjectures.RohrbachMeasureCompact

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

variable {μ : Dist} {F : Filter ℕ} [NeBot F]

theorem Limit.on_compact (hc : Limit C) (hf : F ≤ atTop) (h : Tendsto seq F (𝓝 μ))
    {K : Set ℝ} (hk : IsCompact K) (hK : K ⊆ Set.Icc 0 1) :
    ENNReal.ofReal (2/C) * volume K ≤ sums μ K := by
  have hp : 0 < C := zero_lt_one.trans_le hc.one_le
  have ht := ENNReal.tendsto_ofReal ((hc.estimate K).mono_left hf)
  have he := ht.limsup_eq
  rw [ENNReal.ofReal_mul (by positivity),Measure.real,
    ENNReal.ofReal_toReal hk.measure_lt_top.ne] at he
  rw [← he,Set.measure_eq_iInf_isOpen K (sums μ)]
  refine le_iInf fun U => le_iInf fun hu => le_iInf fun hU => ?_
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open hU hu
  have hl := (estimate_eventually hK hδ).filter_mono hf
  exact (limsup_le_limsup hl).trans
    ((closed_upper h (Metric.isClosed_cthickening (δ:=δ) (E:=K))).trans
      (measure_mono hsub))

theorem Limit.attain (hc : Limit C) : 2/C ∈ admissible := by
  obtain ⟨μ,G,hn,hg,h⟩ := compact_limit seq
  refine ⟨μ,Measure.le_iff.mpr fun S hs => ?_⟩
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs,
    (hs.inter measurableSet_Icc).measure_eq_iSup_isCompact volume]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
  exact (hc.on_compact hg h hk (hK.trans Set.inter_subset_right)).trans
    (measure_mono (hK.trans Set.inter_subset_left))

end
end Rohrbach
