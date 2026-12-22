import Conjectures.GrinshpanLoewnerClock
import Conjectures.GrinshpanAnalyticDensity

/-!
# One-slit density in the classical normalization

The hypothesis Density below isolates the geometric input. It concerns
only normalized univalent functions. The normalized terminal maps are
limits of the classical solutions as in equations (4) and (5) of
Prokhorov and Vasil'ev, https://arxiv.org/pdf/nlin/0412016#page=4.
The time limit for an individual curve is pointwise. Local uniform
convergence is assumed for the approximating sequence of terminal maps.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Filter
open scoped Topology
noncomputable section

variable {w : ℝ → ℂ → ℂ} {u : ℝ → ℝ} {g : ℂ → ℂ}

theorem Representation.radial (h : Representation w u g) :
    Curve (curve w g) (direction u) := by
  refine ⟨?_,?_,?_,?_,?_,control_continuous h,?_,fun _ hx _ hz => curve_deriv h hx hz⟩
  · intro x hx
    unfold curve
    split
    · exact h.endpoint
    exact (h.holomorphic _ (clock_maps hx)).const_mul _
  · intro x hx
    unfold curve
    split
    · exact h.normalized
    obtain ⟨h₀,h₁⟩ := h.center _ (clock_maps hx)
    have hd := (h.holomorphic _ (clock_maps hx)).differentiableAt
      (ball_mem_nhds 0 zero_lt_one)
    constructor
    · simp only [h₀,mul_zero]
    rw [deriv_const_mul _ hd,h₁,← Complex.ofReal_mul,← Real.exp_add,
      add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  · intro z hz
    simp [curve,clock,h.initial _ hz]
  · intro x hx z hz
    rw [curve,ite_eq_right hx.2.ne,← mul_assoc,undo hx.2,one_mul]
    exact h.disk _ (clock_maps (Set.Ico_subset_Icc_self hx)) _ hz
  · intro z hz x hx
    rcases hx.2.eq_or_lt with he|he
    · subst x
      have hh : ContinuousWithinAt (fun y => curve w g y z) (Set.Iio 1) 1 := by
        rw [ContinuousWithinAt,show curve w g 1 z = g z by simp [curve]]
        refine ((h.limit z hz).comp clock_limit).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [Function.comp_apply,curve,ite_eq_right (ne_of_lt (show y < 1 from hy))]
      have hu := hh.insert
      rw [Set.Iio_insert] at hu
      exact hu.mono Set.Icc_subset_Iic_self
    exact (curve_deriv h ⟨hx.1,he⟩ hz).continuousWithinAt
  intro x _
  rw [direction,norm_neg,norm_inv,phase_norm,inv_one]

/-- The classical representation and one-slit density theorem, restricted
to the class S of normalized univalent functions on the unit disk. -/
def Density : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → Set.InjOn g (ball 0 1) →
    g 0 = 0 → deriv g 0 = 1 →
    ∃ (F : ℕ → ℂ → ℂ) (w : ℕ → ℝ → ℂ → ℂ) (u : ℕ → ℝ → ℝ),
      (∀ i, Representation (w i) (u i) (F i)) ∧
      TendstoLocallyUniformlyOn F g atTop (ball 0 1)

theorem Density.approximates (h : Density)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : Set.InjOn g (ball 0 1))
    (h₀ : g 0 = 0) (h₁ : deriv g 0 = 1) : ∃ G d, Approximates G d (taylor g) := by
  obtain ⟨F,w,u,hc,ht⟩ := h g hg hi h₀ h₁
  have hu := analytic_approximation (fun i => (hc i).radial) hg (by simpa [curve] using ht)
  exact ⟨_,_,hu.approximates⟩

theorem Density.polynomial (h : Density) {P n : ℕ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hi : Set.InjOn g (ball 0 1))
    (h₀ : g 0 = 0) (h₁ : deriv g 0 = 1)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (g z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Finset.Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (g z)) 0 / k.factorial‖ := by
  obtain ⟨_,_,ha⟩ := h.approximates hg hi h₀ h₁
  exact ha.taylor_bound hg q hq hn

end
end Grinshpan.Flow.Radial.Loewner
