import Conjectures.GrinshpanDirichlet
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean radial variation near the boundary

On any annulus of width at most δ² and inner radius at least 1/2, the
mean radial variation of a univalent disk self-map is O(δ). The constant
is independent of the outer radius R < 1.
-/

namespace Grinshpan.Flow.Radial.Loewner.DiskMap
open Metric Set MeasureTheory
open scoped Real
noncomputable section

variable {f : ℂ → ℂ} {s t R δ : ℝ}

def travel (f : ℂ → ℂ) (s R θ : ℝ) := ∫ t in Icc s R, ‖deriv f (circleMap 0 t θ)‖

def budget : ℝ := 2 * volume.real (ball (0:ℂ) 1) + 2 * π

theorem budget_pos : 0 < budget := by unfold budget; positivity

theorem travel_integrable (h : DiskMap f 1) (hs : 1/2 ≤ s) (hR : R < 1) :
    IntegrableOn (travel f s R) (Icc (-π) π) := by
  have hi := (h.rim_integrable hs hR 1).integral_prod_right
  simp only [pow_one] at hi
  exact hi

private theorem radial_continuous (h : DiskMap f 1) (hs : 1/2 ≤ s) (hR : R < 1) (θ : ℝ) :
    ContinuousOn (fun t => deriv f (circleMap 0 t θ)) (Icc s R) := by
  have hc : ContinuousOn (deriv f) (ball 0 1) :=
    fun _ hz => (h.hol.analyticAt (isOpen_ball.mem_nhds hz)).deriv.continuousAt.continuousWithinAt
  refine hc.comp (f:=fun t => circleMap 0 t θ) (by unfold circleMap; fun_prop) ?_
  exact fun u ht => rim_maps hs hR (t:=univ) (x:=(u,θ)) ⟨ht,mem_univ _⟩

theorem radial_change (h : DiskMap f 1) (hs : 1/2 ≤ s) (hR : R < 1)
    (ht : t ∈ Icc s R) (θ : ℝ) :
    ‖f (circleMap 0 t θ) - f (circleMap 0 s θ)‖ ≤ travel f s R θ := by
  let a := Complex.exp ((θ:ℂ)*Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let F := fun u => f (circleMap 0 u θ)
  let D := fun u => deriv f (circleMap 0 u θ) * a
  have hd : ∀ u ∈ uIcc s t, HasDerivAt F (D u) u := by
    rw [uIcc_of_le ht.1]
    intro u hu
    have hz : circleMap 0 u θ ∈ ball (0:ℂ) 1 :=
      rim_maps hs hR (t:=univ) (x:=(u,θ)) ⟨⟨hu.1,hu.2.trans ht.2⟩,mem_univ _⟩
    have hh := (h.hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simp only [circleMap_zero] at hh
    simpa only [F,D,circleMap_zero,one_mul,a] using!
      (hh.comp (u:ℂ) ((hasDerivAt_id' (u:ℂ)).mul_const a)).comp_ofReal
  have hc := h.radial_continuous hs hR θ
  have hi : IntervalIntegrable D volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (hc.mul continuousOn_const).mono (Icc_subset_Icc_right ht.2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  change ‖F t - F s‖ ≤ _
  rw [← he]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  simp only [D,norm_mul,ha,mul_one,intervalIntegral.integral_of_le ht.1]
  exact setIntegral_mono_set (hc.norm.integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => ⟨hx.1.le,hx.2.trans ht.2⟩)

private theorem travel_bound (h : DiskMap f 1) (hs : 1/2 ≤ s) (hR : R < 1)
    (hsR : s ≤ R) (hδ : 0 < δ) (hw : R-s ≤ δ^2) (θ : ℝ) :
    travel f s R θ ≤ δ * (∫ t in Icc s R, ‖deriv f (circleMap 0 t θ)‖^2) + δ := by
  let u := fun t => ‖deriv f (circleMap 0 t θ)‖
  have hu : ContinuousOn u (Icc s R) := (h.radial_continuous hs hR θ).norm
  have hv : IntegrableOn (fun t => δ * u t ^ 2) (Icc s R) :=
    (continuousOn_const.mul (hu.pow 2)).integrableOn_compact isCompact_Icc
  have ht : IntegrableOn (fun _ => δ⁻¹) (Icc s R) := integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)
  refine (setIntegral_mono_on (hu.integrableOn_compact isCompact_Icc) (hv.add ht)
    measurableSet_Icc ?_).trans ?_
  · intro t _
    change u t ≤ δ * u t ^ 2 + δ⁻¹
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_add,mul_inv_cancel₀ hδ.ne']
    nlinarith only [sq_nonneg (δ*u t-1/2)]
  rw [integral_add' hv ht,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc_of_le hsR,smul_eq_mul]
  exact add_le_add_right (by rw [← div_eq_mul_inv,div_le_iff₀ hδ,← sq]; exact hw) _

theorem mean_travel (h : DiskMap f 1) (hd : MapsTo f (ball 0 1) (ball 0 1))
    (hs : 1/2 ≤ s) (hR : R < 1) (hsR : s ≤ R) (hδ : 0 < δ) (hw : R-s ≤ δ^2) :
    (∫ θ in Icc (-π) π, travel f s R θ) ≤ δ * budget := by
  have hv : IntegrableOn (fun θ => δ * ∫ t in Icc s R, ‖deriv f (circleMap 0 t θ)‖^2)
      (Icc (-π) π) := (h.rim_integrable hs hR 2).integral_prod_right.const_mul δ
  have ht : IntegrableOn (fun _ => δ) (Icc (-π) π) := integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)
  refine (setIntegral_mono_on (h.travel_integrable hs hR) (hv.add ht) measurableSet_Icc
    (fun θ _ => h.travel_bound hs hR hsR hδ hw θ)).trans ?_
  rw [integral_add' hv ht,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]),smul_eq_mul,budget]
  linarith only [mul_le_mul_of_nonneg_left (h.annular_energy hd hs hR) hδ.le]

end
end Grinshpan.Flow.Radial.Loewner.DiskMap
