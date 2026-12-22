import Conjectures.GrinshpanAnalyticCurve
import Conjectures.GrinshpanSlitBound

/-!
# From analytic one-slit approximation to the coefficient inequality

The classical existence and density assertion is isolated as SlitDensity.
Its approximation uses functions of a complex variable and a real time
parameter. It contains no assumptions about coefficient trajectories.

The convention is x = 1−s and W(x,z) = wₛ(z)/s as in inverse.md.
Reflection switches the driver back to the sign used by Direct.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries Filter MeasureTheory Metric
open scoped Topology
noncomputable section

variable {H : ℝ → PowerSeries ℂ} {l : ℝ → ℂ} {W : ℕ → ℝ → ℂ → ℂ}
  {d : ℕ → ℝ → ℂ} {g : ℂ → ℂ}

private theorem involutive (f : PowerSeries ℂ) : reflect (reflect f) = f := by
  simp [reflect,rescale_rescale]

theorem Direct.reflected (h : Direct H l) :
    Direct (fun t => reflect (H t)) (fun t => -l t) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h.initial,reflect,rescale_neg_one_X,neg_neg]
  · intro x hx
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_reflect,coeff_zero_eq_constantCoeff_apply,
      h.const x hx,mul_zero,neg_zero]
  · intro x hx
    rw [coeff_reflect,h.linear x hx]
    simp
  · intro n
    simp only [coeff_reflect,← neg_mul]
    exact (interval_const _).smul (h.ac n)
  · filter_upwards [h.unit] with x hu hx
    rw [norm_neg,hu hx]
  filter_upwards [h.pde,ae_deriv h.ac] with x hp hd hx
  have he : velocity (fun t => reflect (H t)) x = reflect (velocity H x) := by
    ext n
    rw [velocity,coeff_mk,coeff_reflect]
    simp only [coeff_reflect]
    exact ((hd hx n).const_mul ((-1:ℂ)^n)).neg.deriv
  have hu := congrArg (rescale (-1)) (hp hx)
  simp only [map_mul,map_pow,map_sub,map_one,map_neg,rescale_constant] at hu
  rw [he]
  simp only [reflect,map_mul,map_neg]
  linear_combination -hu

theorem analytic_approximation (hc : ∀ i, Curve (W i) (d i))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (ht : TendstoLocallyUniformlyOn (fun i => W i 1) g atTop (ball 0 1)) :
    SlitApproximation (fun i t => reflect (taylor (W i t))) d
      (fun i => W i 1) g := by
  refine ⟨hg,fun i => (hc i).holomorphic 1 ⟨zero_le_one,le_rfl⟩,ht,
    fun i => by simpa only [neg_neg] using (hc i).direct.reflected,?_⟩
  exact fun i => (involutive _).symm

/-- Classical input. The affine normalization of each univalent disk map
is a local uniform limit of terminal maps of the one-slit equation. -/
def SlitDensity : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → Set.InjOn g (ball 0 1) →
    ∃ (W : ℕ → ℝ → ℂ → ℂ) (d : ℕ → ℝ → ℂ), (∀ i, Curve (W i) (d i)) ∧
      TendstoLocallyUniformlyOn (fun i => W i 1) (normalize g) atTop (ball 0 1)

theorem SlitDensity.radial (h : SlitDensity) : RadialDensity := by
  intro g hg hi
  obtain ⟨W,d,hc,ht⟩ := h g hg hi
  have hu : DifferentiableOn ℂ (normalize g) (ball 0 1) :=
    (hg.sub (differentiableOn_const _)).div_const _
  exact ⟨_,_,(analytic_approximation hc hu ht).approximates⟩

/-- Grinshpan's polynomial composition inequality conditional on
the classical slit representation and density theorem. -/
theorem SlitDensity.polynomial (h : SlitDensity) {P n : ℕ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : Set.InjOn g (ball 0 1))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ :=
  analytic_polynomial h.radial hg hi q hq hn

end
end Grinshpan.Flow.Radial
