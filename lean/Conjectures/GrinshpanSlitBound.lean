import Conjectures.GrinshpanCubicClosure
import Conjectures.GrinshpanSlitFlow
import Conjectures.GrinshpanTaylor

/-!
# The coefficient inequality under radial slit approximation

A direct radial curve produces its own logarithmic flow, so no
additional equation or coefficient bound is needed on an approximating
sequence. The remaining classical input is RadialDensity below. The
argument only uses convergence of the Taylor coefficients, which follows
from local uniform convergence of holomorphic approximants.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries Metric
noncomputable section

variable {n P : ℕ} {f : PowerSeries ℂ} {G : ℕ → ℝ → PowerSeries ℂ} {d : ℕ → ℝ → ℂ}
  {g : ℂ → ℂ} {F : ℕ → ℂ → ℂ}

theorem Direct.polynomial {H : ℝ → PowerSeries ℂ} {l : ℝ → ℂ} (h : Direct H l)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (reflect (H 1)))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (reflect (H 1)))‖ := by
  have hb := Linear.flow_polynomial h.flow q hq hn
  rwa [slitFlow_zero h] at hb

theorem Approximates.bound (h : Approximates G d f)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C f)‖ ≤ ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ :=
  polynomial_limit h.converges q fun i => (h.direct i).polynomial q hq hn

theorem Approximates.taylor_bound (h : Approximates G d (taylor g))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (q : Polynomial ℂ) (hq : q.natDegree ≤ P)
    (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ := by
  have hu := h.bound q hq hn
  rw [← taylor_comp (hg.analyticAt (ball_mem_nhds 0 zero_lt_one))] at hu
  simpa only [taylor_coeff] using hu

theorem SlitApproximation.bound (h : SlitApproximation G d F g)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ :=
  h.approximates.taylor_bound h.holomorphic q hq hn

theorem Approximates.affine_bound (h : Approximates G d (taylor g))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (a b : ℂ)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (a * g z + b)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k *
        ‖iteratedDeriv k (fun z => q.eval (a * g z + b)) 0 / k.factorial‖ := by
  let r : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hr : r.natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)
  have hs : (q.comp r).natDegree ≤ P :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hq hr).trans (by simp))
  simpa only [Polynomial.eval_comp,r,Polynomial.eval_add,Polynomial.eval_mul_X,
    Polynomial.eval_C] using h.taylor_bound hg (q.comp r) hs hn

def normalize (g : ℂ → ℂ) (z : ℂ) : ℂ := (g z - g 0) / deriv g 0

/-- The separate slit approximation input, in its coefficientwise form. -/
def RadialDensity : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → Set.InjOn g (ball 0 1) →
    ∃ G d, Approximates G d (taylor (normalize g))

theorem Approximates.normalized_bound (h : Approximates G d (taylor (normalize g)))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ := by
  have h₁ : deriv g 0 ≠ 0 := by
    intro he
    have hu := h.normalized.2
    have hv : normalize g = fun _ => 0 := by funext z; simp [normalize,he]
    simp [taylor_coeff,hv] at hu
  have ha : DifferentiableOn ℂ (normalize g) (ball 0 1) :=
    (hg.sub (differentiableOn_const _)).div_const _
  have hu := h.affine_bound ha (deriv g 0) (g 0) q hq hn
  have he (z : ℂ) : deriv g 0 * normalize g z + g 0 = g z := by
    rw [normalize,mul_div_cancel₀ _ h₁,sub_add_cancel]
  simpa only [he] using hu

/-- Grinshpan's polynomial composition inequality assuming radial slit
density for normalized disk maps. -/
theorem analytic_polynomial (h : RadialDensity) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : Set.InjOn g (ball 0 1)) (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ := by
  obtain ⟨_,_,ha⟩ := h g hg hi
  exact ha.normalized_bound hg q hq hn

end
end Grinshpan.Flow.Radial
