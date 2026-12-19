import Conjectures.SumCurveMeasureComplete
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Group.LIntegral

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
/-- A probability density, zero almost everywhere outside the unit interval.
Changing the values at the endpoints is immaterial. -/
structure PDF (ρ : ℝ → ℝ≥0∞) : Prop where
  measurable : Measurable ρ
  mass : (∫⁻ x, ρ x) = 1
  support : ∀ᵐ x, ρ x ≠ 0 → x ∈ Set.Ico (0:ℝ) 1

def lawOf (ρ : ℝ → ℝ≥0∞) : Measure ℝ := volume.withDensity ρ

theorem law_mass (ρ : ℝ → ℝ≥0∞) : lawOf ρ Set.univ = ∫⁻ x, ρ x := by
  rw [lawOf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

theorem PDF.law (h : PDF ρ) : ContinuousLaw (lawOf ρ) := by
  refine ⟨⟨(law_mass _).trans h.mass⟩,withDensity_absolutelyContinuous _ _,?_⟩
  exact (ae_withDensity_iff h.measurable).mpr h.support

theorem ContinuousLaw.pdf (h : ContinuousLaw μ) :
    ∃ ρ, PDF ρ ∧ lawOf ρ = μ := by
  have := h.prob
  have hh := μ.measurable_rnDeriv volume
  have he : lawOf (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq _ _ h.ac
  refine ⟨_,⟨hh,?_,?_⟩,he⟩
  · rw [← law_mass,he,measure_univ]
  apply (ae_withDensity_iff hh).mp
  exact show Based (lawOf (μ.rnDeriv volume)) 1 by rw [he];exact h.support

theorem law_order (hm : Measurable ρ) : lawOf ρ ≤ lawOf σ ↔ ρ ≤ᵐ[volume] σ := by
  refine ⟨fun h => ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm ?_,withDensity_mono⟩
  intro S hs _
  rw [← withDensity_apply _ hs,← withDensity_apply _ hs]
  exact h S

def autoConv (ρ : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ y, ρ y * ρ (x-y)

theorem autoConv_measurable (h : Measurable ρ) : Measurable (autoConv ρ) := by
  unfold autoConv
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

end
end SumCurve
