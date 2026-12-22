import Conjectures.GrinshpanUnivalentDisk

/-!
# Quantitative stability in Schwarz's lemma

For U fixing zero and mapping the disk into itself, the analytic function
q(z) = 1−U(z)/z has nonnegative real part. If q(0) lies in [0,η], apply
Schwarz's lemma to (q−q(0))/(q+η). This bounds U−id uniformly on every
smaller closed disk. The same argument controls an outer composition by
a disk self-map.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set
noncomputable section

variable {f u q : ℂ → ℂ} {d η r : ℝ} {z : ℂ}

private theorem fraction_bound (hq : 0 ≤ z.re) (hd : d ∈ Icc 0 η) (hη : 0 < η) :
    z + (η:ℂ) ≠ 0 ∧ ‖z-(d:ℂ)‖ ≤ ‖z+(η:ℂ)‖ := by
  constructor
  · intro he
    have hu := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hu
    linarith
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm]
  simp [Complex.normSq_apply]
  nlinarith only [mul_self_le_mul_self hd.1 hd.2,mul_nonneg hq hd.1,mul_nonneg hq hη.le]

private theorem positive_real (hq : DifferentiableOn ℂ q (ball 0 1))
    (hr : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (q z).re) (h₀ : q 0 = (d:ℂ))
    (hd : d ∈ Icc 0 η) (hη : 0 < η) (hz : ‖z‖ < 1) :
    (1-‖z‖) * ‖q z‖ ≤ 2*η := by
  let V := fun z => (q z-(d:ℂ))/(q z+(η:ℂ))
  have hv : DifferentiableOn ℂ V (ball 0 1) :=
    (hq.sub_const _).div (hq.add_const _) fun _ hx => (fraction_bound (hr _ hx) hd hη).1
  have hm : MapsTo V (ball 0 1) (closedBall 0 1) := by
    intro x hx
    obtain ⟨hn,hl⟩ := fraction_bound (hr _ hx) hd hη
    unfold V
    rwa [mem_closedBall_zero_iff,norm_div,div_le_one (norm_pos_iff.mpr hn)]
  have ht := Complex.norm_le_norm_of_mapsTo_ball hv hm (by simp [V,h₀]) hz
  have hn := (fraction_bound (hr z (mem_ball_zero_iff.mpr hz)) hd hη).1
  unfold V at ht
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at ht
  have hf := norm_sub_norm_le (q z) (d:ℂ)
  have hu := norm_add_le (q z) (η:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hd.1] at hf
  rw [Complex.norm_real,Real.norm_of_nonneg hη.le] at hu
  linarith only [hf,ht,hd.2,mul_le_mul_of_nonneg_left hu (norm_nonneg z),
    mul_lt_mul_of_pos_right hz hη]

theorem schwarz_error (hu : DifferentiableOn ℂ u (ball 0 1))
    (hm : MapsTo u (ball 0 1) (ball 0 1)) (h₀ : u 0 = 0)
    (h₁ : deriv u 0 = (d:ℂ)) (hd : 1-d ∈ Icc 0 η) (hη : 0 < η) (hz : ‖z‖ < 1) :
    (1-‖z‖)*‖u z-z‖ ≤ 2*η := by
  let q := fun z => 1 - dslope u 0 z
  have hq : DifferentiableOn ℂ q (ball 0 1) :=
    (differentiableOn_const _).sub
      ((Complex.differentiableOn_dslope (ball_mem_nhds 0 zero_lt_one)).mpr hu)
  have hr (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : 0 ≤ (q x).re := by
    have hb : MapsTo u (ball 0 1) (closedBall (u 0) 1) :=
      h₀.symm ▸ hm.mono_right ball_subset_closedBall
    have ht := Complex.norm_dslope_le_div_of_mapsTo_ball hu hb hx
    unfold q
    rw [Complex.sub_re,Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (by simpa using ht))
  have he : q 0 = ((1-d:ℝ):ℂ) := by simp [q,h₁]
  have hs := positive_real hq hr he hd hη hz
  have hx : z*q z = z-u z := by
    have hv := sub_smul_dslope u 0 z
    simp only [sub_zero,h₀,smul_eq_mul] at hv
    unfold q
    rw [mul_sub,mul_one,hv]
  rw [norm_sub_rev,← hx,norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hz.le)
    (sub_nonneg.mpr hz.le)).trans hs

private theorem disk_lipschitz (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hr : r < 1) {x y : ℂ}
    (hx : x ∈ closedBall (0:ℂ) r) (hy : y ∈ closedBall (0:ℂ) r) :
    ‖f x - f y‖ ≤ (2/(1-r))*‖x-y‖ := by
  apply (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => hf.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr hw))) _ hy hx
  intro w hw
  have hs : ball w (1-r) ⊆ ball (0:ℂ) 1 :=
    ball_subset_ball' (by linarith [mem_closedBall.mp hw])
  refine Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hs) ?_ (sub_pos.mpr hr)
  intro v hv
  rw [mem_closedBall,dist_eq_norm_sub]
  refine (norm_sub_le _ _).trans ?_
  linarith [mem_ball_zero_iff.mp (hm (hs hv)),
    mem_ball_zero_iff.mp (hm (closedBall_subset_ball hr hw))]

theorem schwarz_composition (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf' : MapsTo f (ball 0 1) (ball 0 1)) (hu : DifferentiableOn ℂ u (ball 0 1))
    (hm : MapsTo u (ball 0 1) (ball 0 1)) (h₀ : u 0 = 0)
    (h₁ : deriv u 0 = (d:ℂ)) (hd : 1-d ∈ Icc 0 η) (hη : 0 < η) (hz : ‖z‖ < 1) :
    ‖f z - f (u z)‖ ≤ 4*η/(1-‖z‖)^2 := by
  have ht := Complex.norm_le_norm_of_mapsTo_ball hu (hm.mono_right ball_subset_closedBall) h₀ hz
  have hs := schwarz_error hu hm h₀ h₁ hd hη hz
  have hh := sub_pos.mpr hz
  refine (disk_lipschitz hf hf' hz (mem_closedBall_zero_iff.mpr le_rfl)
    (mem_closedBall_zero_iff.mpr ht)).trans ?_
  rw [norm_sub_rev]
  field_simp
  linarith

end
end Grinshpan.Flow.Radial.Loewner
