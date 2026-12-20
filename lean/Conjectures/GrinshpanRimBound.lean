import Conjectures.GrinshpanAnnular
import Conjectures.GrinshpanDiskExterior

/-!
# A Cauchy bound from radial crossings

If every radius meets a specified set between s and R and a polynomial
is small on that set, Cauchy's formula bounds the polynomial throughout
the inner disk. The variation error is uniform in R.
-/

namespace Grinshpan.Flow.Radial.Loewner.DiskMap
open Metric Set MeasureTheory
open scoped Real
noncomputable section

variable {f g : ℂ → ℂ} {s R δ M ε : ℝ} {z : ℂ}

theorem circle_continuous (hg : DifferentiableOn ℂ g (ball 0 1)) (hs : 0 < s)
    (hs' : s < 1) : Continuous (fun θ => g (circleMap 0 s θ)) := by
  exact hg.continuousOn.comp_continuous (by unfold circleMap; fun_prop) fun θ =>
    closedBall_subset_ball hs' (circleMap_mem_closedBall _ hs.le θ)

theorem cauchy_rim (hg : DifferentiableOn ℂ g (ball 0 1)) (hs' : s < 1) (hz : ‖z‖ < s) :
    (s-‖z‖) * (2*π * ‖g z‖) ≤ ∫ θ in Icc (-π) π, ‖g (circleMap 0 s θ)‖ := by
  have hs := (norm_nonneg z).trans_lt hz
  have hgap : 0 < s-‖z‖ := sub_pos.mpr hz
  have he := (hg.mono (closedBall_subset_ball hs')).circleIntegral_sub_inv_smul
    (mem_ball_zero_iff.mpr hz)
  have hv : ‖(2*π*Complex.I:ℂ) • g z‖ = 2*π*‖g z‖ := by simp
  have hu := ((periodic_circleMap 0 s).comp (fun w => ‖g w‖)).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring,zero_add] at hu
  simp only [Function.comp_apply] at hu
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    hu,← hv,← he,circleIntegral,← le_div_iff₀' hgap,← intervalIntegral.integral_div]
  refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
    (Filter.Eventually.of_forall fun θ _ => ?_)
    (((circle_continuous hg hs hs').norm.div_const _).intervalIntegrable _ _)
  have ha : s-‖z‖ ≤ ‖circleMap 0 s θ-z‖ := by
    simpa only [norm_circleMap_zero,abs_of_pos hs] using norm_sub_norm_le (circleMap 0 s θ) z
  simp only [norm_smul,norm_inv]
  have hd : ‖deriv (circleMap 0 s) θ‖ ≤ 1 := by simpa [abs_of_pos hs] using hs'.le
  rw [div_eq_inv_mul]
  exact (mul_le_of_le_one_left (by positivity) hd).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hgap ha)
      (norm_nonneg _))

/-- A uniform pointwise estimate for a polynomial small on a set that the
image of each radial segment meets. -/
theorem rim_bound (h : DiskMap f 1) (hd : MapsTo f (ball 0 1) (ball 0 1))
    (hs : 1/2 ≤ s) (hR : R < 1) (hsR : s ≤ R) (hδ : 0 < δ) (hw : R-s ≤ δ^2)
    {p : Polynomial ℂ} (hM : 0 < M) (hp : ∀ z ∈ closedBall (0:ℂ) 1, ‖p.derivative.eval z‖ ≤ M)
    (hh : ∀ θ ∈ Icc (-π) π, ∃ t ∈ Icc s R, ‖p.eval (f (circleMap 0 t θ))‖ ≤ ε)
    (hz : ‖z‖ < s) :
    (s-‖z‖) * (2*π * ‖p.eval (f z)‖) ≤ 2*π*ε + M * (δ * budget) := by
  have ht : 0 < s := by linarith
  have hs' := hsR.trans_lt hR
  have hg : DifferentiableOn ℂ (fun z => p.eval (f z)) (ball 0 1) :=
    p.differentiable.comp_differentiableOn h.hol
  have hu : IntegrableOn (fun θ => ‖p.eval (f (circleMap 0 s θ))‖) (Icc (-π) π) :=
    (circle_continuous hg ht hs').norm.continuousOn.integrableOn_compact isCompact_Icc
  have hv : IntegrableOn (fun _ => ε) (Icc (-π) π) :=
    integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)
  have hi := (h.travel_integrable hs hR).const_mul M
  refine (cauchy_rim hg hs' hz).trans ((setIntegral_mono_on hu (hv.add hi)
    measurableSet_Icc ?_).trans ?_)
  · intro θ hθ
    obtain ⟨t,htt,hq⟩ := hh θ hθ
    have hb (a : ℝ) (ha : a ∈ Icc s R) : f (circleMap 0 a θ) ∈ closedBall (0:ℂ) 1 :=
      ball_subset_closedBall (hd (rim_maps hs hR (t:=univ) (x:=(a,θ)) ⟨ha,mem_univ _⟩))
    have hc := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ => p.differentiableAt) (fun x hx => by
        rw [(p.hasDerivAt x).deriv]
        exact hp x hx) (hb s ⟨le_rfl,hsR⟩) (hb t htt)
    have hm := hc.trans (mul_le_mul_of_nonneg_left (h.radial_change hs hR htt θ) hM.le)
    rw [norm_sub_rev] at hm
    change ‖p.eval (f (circleMap 0 s θ))‖ ≤ ε + M * travel f s R θ
    linarith only [hq,hm,norm_sub_norm_le (p.eval (f (circleMap 0 s θ)))
      (p.eval (f (circleMap 0 t θ)))]
  rw [integral_add' hv hi,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]),smul_eq_mul,show π - -π = 2*π by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.mean_travel hd hs hR hsR hδ hw) hM.le) _

end
end Grinshpan.Flow.Radial.Loewner.DiskMap
