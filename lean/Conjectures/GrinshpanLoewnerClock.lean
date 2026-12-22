import Conjectures.GrinshpanCurveRegularity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# From the classical Löwner clock to the radial parameter

Equations (4) and (5) on page 4 of Prokhorov and Vasil'ev,
https://arxiv.org/pdf/nlin/0412016#page=4, use t ≥ 0, w(0,z) = z
and the phase exp(i u(t)). The derivative in Representation.ode is
with respect to t, with a right derivative at zero.

Set x = 1 − exp(−t). The radial derivative is with respect to x,
and the normalized function is W(x,z) = exp(t) w(t,z). The driving
direction in rate is −1/exp(i u(t)).
-/

namespace Grinshpan.Flow.Radial.Loewner
open Set Metric Filter
open scoped Topology
noncomputable section

def phase (u : ℝ → ℝ) (t : ℝ) := Complex.exp ((u t : ℂ) * Complex.I)

def rhs (q w : ℂ) := -w * (q+w) / (q-w)

/-- A one-slit representation with a continuous real control.
The endpoint and all intermediate maps are holomorphic in the disk.
The endpoint limit is pointwise in z. -/
structure Representation (w : ℝ → ℂ → ℂ) (u : ℝ → ℝ) (g : ℂ → ℂ) : Prop where
  endpoint : DifferentiableOn ℂ g (ball 0 1)
  normalized : g 0 = 0 ∧ deriv g 0 = 1
  holomorphic : ∀ t ≥ 0, DifferentiableOn ℂ (w t) (ball 0 1)
  center : ∀ t ≥ 0, w t 0 = 0 ∧ deriv (w t) 0 = (Real.exp (-t) : ℂ)
  disk : ∀ t ≥ 0, ∀ z ∈ ball (0:ℂ) 1, ‖w t z‖ < 1
  initial : ∀ z ∈ ball (0:ℂ) 1, w 0 z = z
  control : ContinuousOn u (Ici 0)
  ode : ∀ t ≥ 0, ∀ z ∈ ball (0:ℂ) 1,
    HasDerivWithinAt (fun s => w s z) (rhs (phase u t) (w t z)) (Ici 0) t
  limit : ∀ z ∈ ball (0:ℂ) 1,
    Tendsto (fun t => (Real.exp t:ℂ) * w t z) atTop (𝓝 (g z))

def clock (x : ℝ) := -Real.log (1-x)
def direction (u : ℝ → ℝ) (x : ℝ) := -(phase u (clock x))⁻¹

def curve (w : ℝ → ℂ → ℂ) (g : ℂ → ℂ) (x : ℝ) : ℂ → ℂ :=
  if x = 1 then g else fun z => (Real.exp (clock x):ℂ)*w (clock x) z

variable {x : ℝ} {z q a b : ℂ} {w : ℝ → ℂ → ℂ} {u : ℝ → ℝ} {g : ℂ → ℂ}

theorem clock_maps : MapsTo clock (Icc 0 1) (Ici 0) := by
  intro y hy
  exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hy.2) (sub_le_self _ hy.1))

theorem amplitude (hx : x < 1) : Real.exp (clock x) = (1-x)⁻¹ := by
  rw [clock,Real.exp_neg,Real.exp_log (sub_pos.mpr hx)]

theorem undo (hx : x < 1) : ((1-x:ℝ):ℂ) * (Real.exp (clock x):ℂ) = 1 := by
  rw [← Complex.ofReal_mul,amplitude hx,mul_inv_cancel₀ (sub_pos.mpr hx).ne',Complex.ofReal_one]

theorem clock_deriv (hx : x < 1) : HasDerivAt clock (Real.exp (clock x)) x := by
  have hh := (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx).ne').neg
  rw [amplitude hx]
  simpa only [neg_div,neg_neg,one_div] using! hh

theorem clock_limit : Tendsto clock (𝓝[<] 1) atTop := by
  have hh : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hs : ContinuousWithinAt (fun y : ℝ => 1-y) (Iio 1) 1 :=
        (continuous_const.sub continuous_id').continuousWithinAt
      simpa only [sub_self] using hs.tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact sub_pos.mpr (show y < 1 from hy)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hh)

theorem phase_norm (u : ℝ → ℝ) (t : ℝ) : ‖phase u t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem control_continuous (h : Representation w u g) : ContinuousOn (direction u) (Ico 0 1) := by
  have ht : ContinuousOn clock (Ico 0 1) :=
    fun _ hx => (clock_deriv hx.2).continuousAt.continuousWithinAt
  have hu := h.control.comp ht (clock_maps.mono_left Ico_subset_Icc_self)
  have hh : ContinuousOn (fun x => phase u (clock x)) (Ico 0 1) :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hu).mul continuousOn_const)
  exact (hh.inv₀ (fun _ _ => Complex.exp_ne_zero _)).neg

private theorem rate_eq (hq : ‖q‖ = 1) (hz : ‖z‖ < 1)
    (ha : ((1-x:ℝ):ℂ) * a = 1) :
    a*a*z + a*(a*rhs q z) = rate (-q⁻¹) x (a*z) := by
  have hu : q ≠ 0 := norm_pos_iff.mp (by rw [hq]; norm_num)
  have hv : q-z ≠ 0 := sub_ne_zero.mpr (fun he => hz.ne (by rw [← he,hq]))
  have he : 1 + -q⁻¹ * ((1-x:ℝ):ℂ) * (a*z) = (q-z)/q := by
    rw [mul_assoc,← mul_assoc ((1-x:ℝ):ℂ),ha,one_mul]
    field_simp
    ring
  rw [rate,he,rhs]
  field_simp
  ring

theorem curve_deriv (h : Representation w u g) (hx : x ∈ Ico (0:ℝ) 1)
    (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivWithinAt (fun y => curve w g y z)
      (rate (direction u x) x (curve w g x z)) (Icc 0 1) x := by
  have ht := clock_maps (Ico_subset_Icc_self hx)
  have hv := (clock_deriv hx.2).hasDerivWithinAt (s:=Icc 0 1)
  have hh := (h.ode _ ht z hz).scomp x hv clock_maps
  rw [Complex.real_smul] at hh
  have hp := ((Real.hasDerivAt_exp (clock x)).comp x (clock_deriv hx.2)).ofReal_comp
  have hu := hp.hasDerivWithinAt.mul hh
  simp only [Complex.ofReal_mul,Function.comp_apply] at hu
  rw [rate_eq (phase_norm u (clock x))
    (h.disk _ ht z hz) (undo hx.2)] at hu
  have he : (fun y => curve w g y z) =ᶠ[𝓝[Icc 0 1] x]
      (fun y => (Real.exp (clock y):ℂ) * w (clock y) z) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hy
    rw [curve,ite_eq_right (ne_of_lt (show y < 1 from hy))]
  rw [show curve w g x z = (Real.exp (clock x):ℂ) * w (clock x) z by
    rw [curve,ite_eq_right hx.2.ne]]
  exact hu.congr_of_eventuallyEq_of_mem he (Ico_subset_Icc_self hx)

end
end Grinshpan.Flow.Radial.Loewner
