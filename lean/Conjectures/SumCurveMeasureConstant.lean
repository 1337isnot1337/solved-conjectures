import Conjectures.SumCurveMeasureConvolution
import Mathlib.MeasureTheory.Function.EssSup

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
/-- The essential supremum can be infinite for an individual density. -/
def bestHeight : ℝ≥0∞ :=
  ⨅ ρ : {ρ // PDF ρ}, essSup (autoConv ρ.val) volume

theorem PDF.limit_iff (h : PDF ρ) (b : ℝ≥0∞) :
    lawOf ρ ∗ lawOf ρ ≤ b • volume ↔ essSup (autoConv ρ) volume ≤ b := by
  rw [← h.convolution,← withDensity_const]
  change lawOf (autoConv ρ) ≤ lawOf (fun _ => b) ↔ _
  rw [law_order (autoConv_measurable h.measurable)]
  constructor
  · exact fun he => essSup_le_of_ae_le b he
  intro he
  filter_upwards [ENNReal.ae_le_essSup (μ:=volume) (autoConv ρ)] with x hx
  exact hx.trans he

theorem best_le (ha : a ∈ bounds) : bestHeight ≤ ENNReal.ofReal a := by
  obtain ⟨_,_,h,hb⟩ := ha
  obtain ⟨μ,hm,he⟩ := h.bound hb
  obtain ⟨ρ,hr,rfl⟩ := hm.pdf
  exact (iInf_le _ (⟨ρ,hr⟩ : {ρ // PDF ρ})).trans ((hr.limit_iff _).mp he)

theorem best_finite : bestHeight ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (best_le first_bound)

theorem best_eq : bestHeight = ENNReal.ofReal height := by
  refine le_antisymm ?_ (le_iInf fun ρ => ?_)
  · rw [← ENNReal.toReal_le_toReal best_finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal height_pos.le]
    refine le_csInf ⟨1,first_bound⟩ fun a ha => ?_
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (best_le ha)
    rwa [ENNReal.toReal_ofReal (height_pos.trans_le (height_le ha)).le] at hl
  by_cases he : essSup (autoConv ρ.val) volume = ⊤
  · rw [he]
    exact le_top
  have hu := ρ.property.law.height_le
    (ENNReal.toReal_nonneg (a:=essSup (autoConv ρ.val) volume))
    ((ρ.property.limit_iff _).mpr (by rw [ENNReal.ofReal_toReal he]))
  exact (ENNReal.ofReal_le_ofReal hu).trans_eq (ENNReal.ofReal_toReal he)

theorem best_real : bestHeight.toReal = height := by
  rw [best_eq,ENNReal.toReal_ofReal height_pos.le]

end
end SumCurve
