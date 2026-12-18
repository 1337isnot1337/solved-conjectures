import Conjectures.SumCurveMeasureConstant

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
def clipped (c : ℝ) (ρ : ℝ → ℝ≥0∞) (x : ℝ) :=
  min 1 (ENNReal.ofReal (c^2/2) * autoConv ρ x)

def value (c : ℝ) (ρ : ℝ → ℝ≥0∞) :=
  (∫⁻ x in Set.Ico (0:ℝ) 2, clipped c ρ x).toReal

def integralValues (c : ℝ) : Set ℝ := {r | ∃ ρ, PDF ρ ∧ r = value c ρ}

theorem PDF.scaled (h : PDF ρ) (c : ℝ) :
    ENNReal.ofReal (c^2/2) • (lawOf ρ ∗ lawOf ρ) =
      lawOf (ENNReal.ofReal (c^2/2) • autoConv ρ) := by
  rw [← h.convolution,lawOf,lawOf,withDensity_smul _ (autoConv_measurable h.measurable)]

theorem one_density : lawOf (fun _ => 1) = volume := by
  simp [lawOf,withDensity_const]

theorem PDF.portion (h : PDF ρ) (c : ℝ) :
    Portion (lawOf ρ) (lawOf (clipped c ρ)) c := by
  have hb : lawOf (clipped c ρ) ≤ volume := by
    apply le_trans _ one_density.le
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  have he : lawOf (clipped c ρ) ≤ ENNReal.ofReal (c^2/2) • (lawOf ρ ∗ lawOf ρ) := by
    rw [h.scaled]
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
  have := h.law.prob
  have := finite_scaled (lawOf ρ ∗ lawOf ρ) (c^2/2)
  exact ⟨isFiniteMeasure_of_le _ he,hb,he⟩

theorem PDF.area (h : PDF ρ) (c : ℝ) :
    (lawOf (clipped c ρ)).real Set.univ = value c ρ := by
  have he := h.law.support.sum.of_le (h.portion c).scale
  have hh := congrArg (fun μ : Measure ℝ => μ Set.univ)
    (Measure.restrict_eq_self_of_ae_mem he)
  simp only [Measure.restrict_apply_univ] at hh
  rw [Measure.real,← hh,lawOf,withDensity_apply _ measurableSet_Ico,value]

theorem PDF.largest (h : PDF ρ) (hp : Portion (lawOf ρ) ν c) :
    ν ≤ lawOf (clipped c ρ) := by
  have := hp.finite
  have he : lawOf (ν.rnDeriv volume) = ν := Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le hp.bounded)
  have hm := ν.measurable_rnDeriv volume
  rw [← he,law_order hm]
  have hv := (law_order hm).mp (he.le.trans (hp.bounded.trans one_density.ge))
  have hs := (law_order hm).mp (he.le.trans (hp.scale.trans (h.scaled c).le))
  filter_upwards [hv,hs] with x hx hy
  exact le_min hx hy

end
end SumCurve
