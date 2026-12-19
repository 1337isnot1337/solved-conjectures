import Conjectures.SumCurveMeasureIntegral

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
theorem PDF.value_finite (h : PDF ρ) (c : ℝ) :
    (∫⁻ x in Set.Ico (0:ℝ) 2, clipped c ρ x) ≠ ⊤ := by
  have := (h.portion c).finite
  rw [← withDensity_apply _ measurableSet_Ico]
  exact measure_ne_top (lawOf (clipped c ρ)) _

theorem PDF.maximum (h : PDF ρ) (hp : Portion (lawOf ρ) ν c) :
    ν.real Set.univ ≤ value c ρ := by
  have := (h.portion c).finite
  rw [← h.area]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h.largest hp _)

theorem integral_formula (hc : 0 < c) : IsLUB (integralValues c) (curve c) := by
  constructor
  · rintro _ ⟨ρ,hr,rfl⟩
    rw [← hr.area]
    exact (hr.portion c).le_curve hr.law hc.le
  intro b hb
  apply (curve_measures hc).2
  rintro _ ⟨μ,ν,h,hp,rfl⟩
  obtain ⟨ρ,hr,rfl⟩ := h.pdf
  exact (hr.maximum hp).trans (hb ⟨ρ,hr,rfl⟩)

theorem curve_eq (hc : 0 < c) : curve c = sSup (integralValues c) := by
  have h := integral_formula hc
  have hn : (integralValues c).Nonempty := by
    obtain ⟨ρ,hr,_⟩ := unit_law.as_measure.pdf
    exact ⟨_,ρ,hr,rfl⟩
  exact h.csSup_eq hn |>.symm

end
end SumCurve
