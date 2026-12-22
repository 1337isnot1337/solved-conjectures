import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Inverses and conformal radii of disk images

At a regular point y, the reciprocal of the divided difference
(f(z)−f(y))/(z−y) is holomorphic. On a fixed circle around x, the
denominator stays bounded away from zero for y close to x. The maximum
principle at y then rules out a zero derivative at x.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set Filter Function
open scoped Topology
noncomputable section

structure DiskMap (f : ℂ → ℂ) (R : ℝ) : Prop where
  hol : DifferentiableOn ℂ f (ball 0 R)
  inj : InjOn f (ball 0 R)

namespace DiskMap
variable {R r : ℝ} {f g : ℂ → ℂ} {x y : ℂ}

theorem mono (h : DiskMap f R) (hr : r ≤ R) : DiskMap f r :=
  ⟨h.hol.mono (ball_subset_ball hr),h.inj.mono (ball_subset_ball hr)⟩

private theorem frequent (h : DiskMap f R) (hx : x ∈ ball (0:ℂ) R) :
    ∃ᶠ y in 𝓝 x, deriv f y ≠ 0 := by
  by_contra hbad
  have hev : ∀ᶠ y in 𝓝 x, deriv f y = 0 := by simpa using hbad
  obtain ⟨s,hs,hu⟩ := Metric.mem_nhds_iff.mp (hev.and (eventually_mem_set.mpr
    (isOpen_ball.mem_nhds hx)))
  have hu' : ball x s ⊆ ball (0:ℂ) R := fun _ hz => (hu hz).2
  obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x:=x) (r:=s/2) |>.mpr (by positivity)
  have hz' : z ∈ ball x s := by rw [mem_ball,mem_sphere.mp hz]; linarith
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (h.hol.mono hu') (fun _ ht => (hu ht).1) hz' (mem_ball_self hs)
  exact ne_of_mem_sphere hz (by positivity) (h.inj (hu' hz') hx he)

private theorem slope_ne (h : DiskMap f R) (hy : y ∈ ball (0:ℂ) R) (hd : deriv f y ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : dslope f y z ≠ 0 := by
  by_cases he : z = y
  · rwa [he,dslope_same]
  rw [dslope_of_ne _ he,slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr (fun hu => he (h.inj hz hy hu))) (sub_ne_zero.mpr he)

theorem regular (h : DiskMap f R) (hx : x ∈ ball (0:ℂ) R) : deriv f x ≠ 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have hc : ContinuousOn (fun z => ‖f z-f x‖) (sphere x r) :=
    ((h.hol.continuousOn.mono (sphere_subset_closedBall.trans hb)).sub continuousOn_const).norm
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc
  let ε := ‖f u-f x‖
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
    ne_of_mem_sphere hu hr.ne' (h.inj (hb (sphere_subset_closedBall hu)) hx he))
  intro hz
  have ha := h.hol.analyticAt (isOpen_ball.mem_nhds hx)
  have hv : ∀ᶠ y in 𝓝 x, ‖deriv f y‖ < ε/(4*r) :=
    ha.deriv.continuousAt.norm.eventually (gt_mem_nhds (by simp only [hz,norm_zero]; positivity))
  have hw : ∀ᶠ y in 𝓝 x, ‖f y-f x‖ < ε/2 :=
    (ha.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp; positivity))
  obtain ⟨y,hd,hs,ht,hy⟩ := ((h.frequent hx).and_eventually
    (hv.and (hw.and (eventually_mem_set.mpr (ball_mem_nhds x hr))))).exists
  have hy' := hb (ball_subset_closedBall hy)
  have hq := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hy')).mpr h.hol
  have hq' : DifferentiableOn ℂ (fun z => (dslope f y z)⁻¹) (ball 0 R) :=
    hq.inv fun _ hh => h.slope_ne hy' hd hh
  obtain ⟨z,hz',hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨y,hy⟩ (hq'.diffContOnCl_ball hb)
  have hzm := frontier_ball_subset_sphere hz'
  have he : z ≠ y := by
    rintro rfl
    exact (mem_ball.mp hy).ne (mem_sphere.mp hzm)
  have hh : ‖(dslope f y y)⁻¹‖ ≤ ‖(dslope f y z)⁻¹‖ := hmax (subset_closure hy)
  rw [dslope_same,norm_inv,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr hd)
    (norm_pos_iff.mpr (h.slope_ne hy' hd (hb (sphere_subset_closedBall hzm)))),
    dslope_of_ne _ he,slope_def_field,norm_div,div_le_iff₀ (norm_sub_pos_iff.mpr he)] at hh
  have hm : ε ≤ ‖f z-f x‖ := hmin hzm
  have hu' : ‖z-y‖ ≤ 2*r := by
    rw [← dist_eq_norm_sub]
    linarith [dist_triangle z x y,mem_sphere.mp hzm,dist_comm x y,mem_ball.mp hy]
  have hlt := mul_le_mul_of_nonneg_left hu' (norm_nonneg (deriv f y))
  linarith only [hm,ht,hh,hlt,(lt_div_iff₀ (by positivity : 0 < 4*r)).mp hs,
    norm_sub_le_norm_sub_add_norm_sub (f z) (f y) (f x)]

theorem image_open (h : DiskMap f R) : IsOpen (f '' ball 0 R) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have hu := isOpen_ball.mem_nhds hz
  rw [← (h.hol.analyticAt hu).hasStrictDerivAt.map_nhds_eq (h.regular hz)]
  exact Filter.image_mem_map hu

theorem inverse (h : DiskMap f R) :
    DifferentiableOn ℂ (invFunOn f (ball 0 R)) (f '' ball 0 R) := by
  rintro _ ⟨z,hz,rfl⟩
  have hu := isOpen_ball.mem_nhds hz
  have hv := (h.hol.analyticAt hu).hasStrictDerivAt.to_local_left_inverse (h.regular hz)
    (g:=invFunOn f (ball 0 R)) (by
      filter_upwards [hu] with t ht
      exact h.inj.leftInvOn_invFunOn ht)
  exact hv.hasDerivAt.differentiableAt.differentiableWithinAt

/-- Conformal radius increases under inclusion, for maps with the same center. -/
theorem radius (h : DiskMap f R) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hr : 0 < r) (hR : 0 < R) (he : g 0 = f 0) (hi : g '' ball 0 r ⊆ f '' ball 0 R) :
    ‖deriv g 0‖ * r ≤ ‖deriv f 0‖ * R := by
  let u := invFunOn f (ball 0 R) ∘ g
  have hd : DifferentiableOn ℂ u (ball 0 r) := h.inverse.comp hg fun _ hz => hi ⟨_,hz,rfl⟩
  have h₀ : u 0 = 0 := by
    rw [show u 0 = _ from Function.comp_apply ..,he]
    exact h.inj.leftInvOn_invFunOn (mem_ball_self hR)
  have hu : MapsTo u (ball 0 r) (closedBall (u 0) R) := by
    rw [h₀]
    exact fun _ hz => ball_subset_closedBall (invFunOn_mem (hi ⟨_,hz,rfl⟩))
  have hu' := (le_div_iff₀ hr).mp (Complex.norm_deriv_le_div_of_mapsTo_ball hd hu hr)
  have hv : g =ᶠ[𝓝 0] f ∘ u := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    exact (invFunOn_eq (hi ⟨z,hz,rfl⟩)).symm
  have hw := h.hol.differentiableAt (ball_mem_nhds 0 hR)
  rw [hv.deriv_eq,deriv_comp _ (by rwa [h₀]) (hd.differentiableAt
    (ball_mem_nhds 0 hr)),h₀,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu' (norm_nonneg _)

end DiskMap
end
end Grinshpan.Flow.Radial.Loewner
