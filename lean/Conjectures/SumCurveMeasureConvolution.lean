import Conjectures.SumCurveMeasurePDF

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
theorem integrate_autoConv (hr : Measurable ρ) (hp : Measurable ψ) :
    (∫⁻ z, autoConv ρ z * ψ z) =
      ∫⁻ x, ρ x * ∫⁻ y, ρ y * ψ (x+y) := by
  have he (z) : autoConv ρ z * ψ z = ∫⁻ x, ρ x * ρ (z-x) * ψ z :=
    (lintegral_mul_const _ (by fun_prop)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry;fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_add_left_eq_self (fun z => ρ x * ρ (z-x) * ψ z) x]
  simp only [add_sub_cancel_left,mul_assoc]
  exact lintegral_const_mul _ (by fun_prop)

theorem PDF.integral (h : PDF ρ) (hp : Measurable ψ) :
    (∫⁻ z, ψ z ∂lawOf (autoConv ρ)) = ∫⁻ z, ψ z ∂(lawOf ρ ∗ lawOf ρ) := by
  have hr := h.measurable
  have := h.law.prob
  have hm : Measurable (fun x => ∫⁻ y, ψ (x+y) ∂lawOf ρ) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  rw [Measure.lintegral_conv hp]
  unfold lawOf at *
  rw [lintegral_withDensity_eq_lintegral_mul _ (autoConv_measurable hr) hp,
    lintegral_withDensity_eq_lintegral_mul _ hr hm]
  simp only [Pi.mul_apply]
  rw [integrate_autoConv hr hp]
  refine lintegral_congr fun x => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hr (by fun_prop)]
  rfl

theorem PDF.convolution (h : PDF ρ) : lawOf (autoConv ρ) = lawOf ρ ∗ lawOf ρ := by
  ext S hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs]
  exact h.integral (by measurability)

end
end SumCurve
