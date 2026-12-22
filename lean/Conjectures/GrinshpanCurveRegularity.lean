import Conjectures.GrinshpanTaylor
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regularity in the radial time variable

Write x = 1−s and W(x,z) = wₛ(z)/s. The slit equation in inverse.md
gives the positive numerator in rate. The control is continuous up to
each x < 1. At x = 1 only pointwise continuity of W is used, with
no continuity requirement on the control there.

A barrier on the disk of radius 1/16 bounds the time derivative
uniformly, including as x tends to 1. Compactness then gives uniform
control on the first-order remainder at each interior time.
-/

namespace Grinshpan.Flow.Radial
open Set Metric
noncomputable section

def rate (l : ℂ) (x : ℝ) (w : ℂ) := 2*l*w^2 / (1+l*((1-x:ℝ):ℂ)*w)

/-- A normalized holomorphic curve with the classical one-slit time
equation. The derivative at x = 0 is one-sided. -/
structure Curve (W : ℝ → ℂ → ℂ) (d : ℝ → ℂ) : Prop where
  holomorphic : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (W x) (ball 0 1)
  normalized : ∀ x ∈ Icc (0:ℝ) 1, W x 0 = 0 ∧ deriv (W x) 0 = 1
  initial : ∀ z ∈ ball (0:ℂ) 1, W 0 z = z
  disk : ∀ x ∈ Ico (0:ℝ) 1, ∀ z ∈ ball (0:ℂ) 1, ‖((1-x:ℝ):ℂ) * W x z‖ < 1
  continuous : ∀ z ∈ ball (0:ℂ) 1, ContinuousOn (fun x => W x z) (Icc 0 1)
  driver : ContinuousOn d (Ico 0 1)
  unit : ∀ x ∈ Ico (0:ℝ) 1, ‖d x‖ = 1
  ode : ∀ x ∈ Ico (0:ℝ) 1, ∀ z ∈ ball (0:ℂ) 1,
    HasDerivWithinAt (fun y => W y z) (rate (d x) x (W x z)) (Icc 0 1) x

namespace Curve
variable {W : ℝ → ℂ → ℂ} {d : ℝ → ℂ} {x y : ℝ} {z l : ℂ}

theorem small_disk : closedBall (0:ℂ) (1/16) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)

private theorem lower (hl : ‖l‖ = 1) (hx : x ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ 1/8) :
    7/8 ≤ ‖1 + l * ((1-x:ℝ):ℂ) * z‖ := by
  have hu : ‖l * ((1-x:ℝ):ℂ) * z‖ ≤ 1/8 := by
    rw [norm_mul,norm_mul,hl,one_mul,Complex.norm_real,Real.norm_of_nonneg
      (sub_nonneg.mpr hx.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hx.1)).trans hz
  have hh := norm_sub_le (1 + l * ((1-x:ℝ):ℂ) * z) (l * ((1-x:ℝ):ℂ) * z)
  rw [add_sub_cancel_right,norm_one] at hh
  linarith only [hu,hh]

private theorem upper (hl : ‖l‖ = 1) (hx : x ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ 1/8) :
    ‖rate l x z‖ < 1/16 := by
  have hu := lower hl hx hz
  rw [rate,norm_div,norm_mul,norm_mul,norm_pow,hl,Complex.norm_ofNat,
    div_lt_iff₀ (by linarith only [hu])]
  nlinarith only [hu,hz,norm_nonneg z]

theorem bound (h : Curve W d) (hx : x ∈ Icc (0:ℝ) 1)
    (hz : z ∈ closedBall (0:ℂ) (1/16)) : ‖W x z‖ ≤ 1/8 := by
  have hv := small_disk hz
  have ha : ‖W 0 z‖ ≤ 1/16 + 1/16*(0:ℝ) := by
    rw [h.initial z hv,mul_zero,add_zero]
    simpa using hz
  have hb (t : ℝ) : HasDerivAt (fun u => 1/16 + 1/16*u) (1/16) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (1/16)).const_add (1/16))
  have hh : ‖W x z‖ ≤ 1/16 + 1/16*x := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (h.continuous z hv)
      (fun t ht => (h.ode t ht z hv).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      ha hb ?_ hx
    intro t ht he
    exact upper (h.unit t ht) (Ico_subset_Icc_self ht) (by linarith only [he,ht.2])
  linarith only [hh,hx.2]

private theorem lip_aux (h : Curve W d) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ closedBall (0:ℂ) (1/16)) (hxy : x ≤ y) :
    ‖W y z - W x z‖ ≤ 1 * (y-x) := by
  have hu := small_disk hz
  have hm : Ico x y ⊆ Ico (0:ℝ) 1 := Ico_subset_Ico hx.1 hy.2
  refine norm_image_sub_le_of_norm_deriv_right_le_segment
    ((h.continuous z hu).mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => (h.ode t (hm ht) z hu).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem (hm ht)))
    ?_ y ⟨hxy,le_rfl⟩
  intro t ht
  have ht' := Ico_subset_Icc_self (hm ht)
  exact (upper (h.unit t (hm ht)) ht' (h.bound ht' hz)).le.trans (by norm_num)

theorem lip (h : Curve W d) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ closedBall (0:ℂ) (1/16)) :
    dist (W y z) (W x z) ≤ dist y x := by
  rw [dist_eq_norm,Real.dist_eq]
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    simpa only [one_mul] using h.lip_aux hx hy hz hxy
  rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hyx)]
  simpa only [one_mul] using h.lip_aux hy hx hz hyx

def speed (W : ℝ → ℂ → ℂ) (d : ℝ → ℂ) (x : ℝ) (z : ℂ) :=
  rate (d x) x (W x z)

private theorem rate_uniform : UniformContinuousOn
    (fun p : ℂ × ℝ × ℂ => rate p.1 p.2.1 p.2.2)
    (sphere (0:ℂ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) (1/8)) := by
  apply ((isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))).uniformContinuousOn_of_continuous
  unfold rate
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  rintro ⟨l,x,z⟩ ⟨hl,hx,hz⟩
  have hv := lower (l:=l) (z:=z) (by simpa using hl) hx (by simpa using hz)
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/8) hv)

private theorem speed_uniform (h : Curve W d) (hx : x ∈ Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Ioo (0:ℝ) 1, dist y x < δ → ∀ z ∈ closedBall (0:ℂ) (1/16),
      ‖speed W d y z - speed W d x z‖ ≤ ε := by
  obtain ⟨η,hη,hu⟩ := uniformContinuousOn_iff.mp rate_uniform ε hε
  obtain ⟨δ,hδ,hd⟩ := continuousWithinAt_iff.mp (h.driver x (Ioo_subset_Ico_self hx)) η hη
  refine ⟨min η δ,lt_min hη hδ,?_⟩
  intro y hy hyx z hz
  have hm (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (d t,t,W t z) ∈ sphere (0:ℂ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) (1/8) :=
    ⟨by simpa using h.unit t (Ioo_subset_Ico_self ht),Ioo_subset_Icc_self ht,
      by simpa using h.bound (Ioo_subset_Icc_self ht) hz⟩
  rw [← dist_eq_norm]
  refine (hu _ (hm y hy) _ (hm x hx) ?_).le
  rw [Prod.dist_eq,Prod.dist_eq]
  obtain ⟨hyη,hyδ⟩ := lt_min_iff.mp hyx
  exact max_lt (hd (Ioo_subset_Ico_self hy) hyδ)
    (max_lt hyη ((h.lip (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hz).trans_lt hyη))

open Filter
open scoped Topology

theorem first_order (h : Curve W d) (hx : x ∈ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0:ℂ) (1/16),
      ‖W y z - W x z - ((y-x:ℝ):ℂ) * speed W d x z‖ ≤ ε * |y-x| := by
  obtain ⟨δ,hδ,hu⟩ := h.speed_uniform hx hε
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,ball_mem_nhds x hδ] with y hy hyx z hz
  let F (t : ℝ) := W t z - (t:ℂ) * speed W d x z
  have hm : Set.uIcc x y ⊆ Ioo (0:ℝ) 1 := (convex_Ioo _ _).ordConnected.uIcc_subset hx hy
  have hs : Set.uIcc x y ⊆ ball x δ :=
    (convex_ball x δ).ordConnected.uIcc_subset (mem_ball_self hδ) hyx
  have hv (t : ℝ) (ht : t ∈ Set.uIcc x y) :
      HasDerivWithinAt F (speed W d t z - speed W d x z) (Set.uIcc x y) t := by
    have hw := (h.ode t (Ioo_subset_Ico_self (hm ht)) z (small_disk hz)).mono
      (hm.trans Ioo_subset_Icc_self)
    have hc := ((hasDerivAt_id' t).ofReal_comp.mul_const (speed W d x z)).hasDerivWithinAt
      (s:=Set.uIcc x y)
    simpa only [one_mul,Complex.ofReal_one] using! hw.sub hc
  have hh := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hv
    (fun t ht => hu t (hm ht) (hs ht) z hz) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs] at hh
  rw [show W y z - W x z - ((y-x:ℝ):ℂ) * speed W d x z = F y - F x by
    unfold F
    push_cast
    ring]
  exact hh

end Curve
end
end Grinshpan.Flow.Radial
