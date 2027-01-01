import Conjectures.PartialCubeProfiles.Euler
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # The Newton potential of the source -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

lemma pd_near {f g : Eu d → ℝ} {x : Eu d} (h : f =ᶠ[𝓝 x] g) (i : Fin d) : pd i f =ᶠ[𝓝 x] pd i g :=
  (eventually_eventually_nhds.2 h).mono fun _ hy => by rw [pd, pd, EventuallyEq.fderiv_eq hy]

lemma pd_cmul {f : Eu d → ℝ} {x : Eu d} (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin d) : pd i (fun y => c * f y) x = c * pd i f x := by
  have h : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x := (hf.hasFDerivAt.const_mul c).fderiv
  rw [pd, pd, h]; rfl

lemma lap_congr {f g : Eu d → ℝ} {x : Eu d} (h : f =ᶠ[𝓝 x] g) : lap f x = lap g x :=
  Finset.sum_congr rfl fun i _ => (pd_near (pd_near h i) i).self_of_nhds

/-- The kernel `|x|^(2-d)`. -/
noncomputable def ker0 (x : Eu d) : ℝ := (‖x‖ ^ 2) ^ (1 - (d : ℝ) / 2)

lemma pd_sq (i : Fin d) (x : Eu d) : pd i (fun x => ‖x‖ ^ 2) x = 2 * x i := by
  rw [pd, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  simp [ev, EuclideanSpace.inner_single_right]

lemma pd_coord (i : Fin d) (x : Eu d) : pd i (fun x : Eu d => x i) x = 1 := by
  have : HasFDerivAt (fun x : Eu d => x i) (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).hasFDerivAt
  rw [pd, this.fderiv]; simp [ev]

lemma sq_ne {x : Eu d} (hx : x ≠ 0) : ‖x‖ ^ 2 ≠ 0 := by simpa using hx

lemma pow_diff {x : Eu d} (hx : x ≠ 0) (α : ℝ) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Eu d => (‖x‖ ^ 2) ^ α) x :=
  (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (sq_ne hx)

lemma pd_pow {x : Eu d} (hx : x ≠ 0) (α : ℝ) (i : Fin d) : pd i (fun x : Eu d => (‖x‖ ^ 2) ^ α) x = 2 * α * (x i * (‖x‖ ^ 2) ^ (α - 1)) := by
  have h1 : DifferentiableAt ℝ (fun x : Eu d => ‖x‖ ^ 2) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt
  rw [pd_comp (g := fun t => t ^ α) h1 (Real.hasDerivAt_rpow_const (Or.inl (sq_ne hx))) i, pd_sq]; ring

/-- The kernel is harmonic away from the origin. -/
lemma lap_ker0 {x : Eu d} (hx : x ≠ 0) : lap ker0 x = 0 := by
  set α := 1 - (d : ℝ) / 2
  have hs : 0 < ‖x‖ ^ 2 := by positivity
  have h1 : ∀ i, pd i (ker0 (d := d)) =ᶠ[𝓝 x] fun x => 2 * α * (x i * (‖x‖ ^ 2) ^ (α - 1)) := fun i =>
    (show ∀ᶠ y in 𝓝 x, y ≠ 0 from isOpen_ne.mem_nhds hx).mono fun y hy => pd_pow hy α i
  have hc : ∀ i, DifferentiableAt ℝ (fun x : Eu d => x i) x := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : Eu d →L[ℝ] ℝ).differentiableAt
  have hp : DifferentiableAt ℝ (fun x : Eu d => (‖x‖ ^ 2) ^ (α - 1)) x := (pow_diff hx _).differentiableAt (by simp)
  have h2 : ∀ i, pd i (pd i (ker0 (d := d))) x = 2 * α * (‖x‖ ^ 2) ^ (α - 1) + 4 * α * (α - 1) * (‖x‖ ^ 2) ^ (α - 1 - 1) * x i ^ 2 := fun i => by
    rw [(pd_near (h1 i) i).self_of_nhds]
    rw [pd_cmul (f := fun x : Eu d => x i * (‖x‖ ^ 2) ^ (α - 1)) ((hc i).mul hp), pd_mul (hc i) hp i, pd_pow hx, pd_coord]; ring
  have h3 : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  have h4 : (‖x‖ ^ 2) ^ (α - 1 - 1) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (α - 1) := by
    rw [Real.rpow_sub_one hs.ne' (α - 1), div_mul_cancel₀ _ hs.ne']
  rw [lap]; simp only [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ (fun i => x i ^ 2), h3, mul_assoc (4 * α * (α - 1)), h4]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α]; ring

/-- A smooth function that equals the kernel outside the unit ball. -/
noncomputable def ker1 (x : Eu d) : ℝ := Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) * ker0 x

lemma ker0_nonneg (x : Eu d) : 0 ≤ ker0 x := by unfold ker0; positivity

lemma ker1_eq {x : Eu d} (hx : 1 ≤ ‖x‖) : ker1 x = ker0 x := by
  rw [ker1, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]

lemma ker1_nonneg (x : Eu d) : 0 ≤ ker1 x := mul_nonneg (Real.smoothTransition.nonneg _) (ker0_nonneg x)
lemma ker1_le (x : Eu d) : ker1 x ≤ ker0 x := mul_le_of_le_one_left (ker0_nonneg x) (Real.smoothTransition.le_one _)

lemma ker1_bdd (hd : 3 ≤ d) (x : Eu d) : ker1 x ≤ (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rcases le_or_gt (‖x‖ ^ 2) (1 / 2) with h | h
  · rw [ker1, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]; positivity
  · exact (ker1_le x).trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h.le (by linarith))

lemma ker1_smooth : Smooth (ker1 (d := d)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have : ker1 (d := d) =ᶠ[𝓝 0] fun _ => 0 := by
      have h1 : ∀ᶠ x : Eu d in 𝓝 0, ‖x‖ ^ 2 < 1 / 2 := (continuous_norm.pow 2).continuousAt.eventually_lt_const (by simp)
      exact h1.mono fun x hx => by rw [ker1, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · refine ContDiffAt.mul ?_ (pow_diff hx _)
    exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contDiffAt

/-- The smoothed point mass `-Δ ker1`. -/
noncomputable def ptm (x : Eu d) : ℝ := -lap ker1 x

lemma ptm_cont : Continuous (ptm (d := d)) := (lap_smooth ker1_smooth).continuous.neg

lemma ptm_zero {x : Eu d} (hx : 1 < ‖x‖) : ptm x = 0 := by
  have h : ker1 =ᶠ[𝓝 x] ker0 := (continuous_norm.continuousAt.eventually_const_lt hx).mono fun y hy => ker1_eq hy.le
  rw [ptm, lap_congr h, lap_ker0 (norm_pos_iff.1 (zero_lt_one.trans hx)), neg_zero]

lemma ptm_supp : HasCompactSupport (ptm (d := d)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Eu d) 1) fun x hx => ptm_zero (by simpa using hx)

lemma lap_affine {f : Eu d → ℝ} (hf : Smooth f) (s : ℝ) (x y : Eu d) : lap (fun y => f (s • (x - y))) y = s ^ 2 * lap f (s • (x - y)) := by
  have h1 : ∀ {f : Eu d → ℝ}, Smooth f → ∀ i y, pd i (fun y => f (s • (x - y))) y = -s * pd i f (s • (x - y)) := fun {f} hf i y => by
    have e1 : HasFDerivAt (fun y : Eu d => s • (x - y)) (s • -ContinuousLinearMap.id ℝ (Eu d)) y := ((hasFDerivAt_id y).const_sub x).const_smul s
    have e2 := (hf.diff (s • (x - y))).hasFDerivAt.comp y e1
    rw [pd, show (fun y => f (s • (x - y))) = f ∘ fun y => s • (x - y) from rfl, e2.fderiv]
    simp [pd]
  rw [lap, lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : pd i (fun y => f (s • (x - y))) = fun y => -s * pd i f (s • (x - y)) := funext fun y => h1 hf i y
  have h2 : Smooth fun y : Eu d => pd i f (s • (x - y)) := (pd_smooth hf i).comp ((contDiff_const.sub contDiff_id).const_smul s)
  rw [e, pd_cmul (h2.diff y), h1 (pd_smooth hf i)]; ring

/-- The smooth kernel at scale `1/s`. -/
noncomputable def kers (s : ℝ) (x : Eu d) : ℝ := s ^ (d - 2) * ker1 (s • x)

lemma kers_eq (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) {x : Eu d} (hx : 1 ≤ s * ‖x‖) : kers s x = ker0 x := by
  have h1 : 1 ≤ ‖s • x‖ := by rwa [norm_smul, Real.norm_of_nonneg hs.le]
  rw [kers, ker1_eq h1, ker0, ker0, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
  have : s ^ (d - 2) * (s ^ 2) ^ (1 - (d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast s (d - 2), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_add hs, Nat.cast_sub (by omega)]
    rw [show ((d : ℝ) - ((2 : ℕ) : ℝ)) + ((2 : ℕ) : ℝ) * (1 - (d : ℝ) / 2) = 0 by push_cast; ring, Real.rpow_zero]
  rw [this, one_mul]

lemma kers_nonneg {s : ℝ} (hs : 0 < s) (x : Eu d) : 0 ≤ kers s x := mul_nonneg (by positivity) (ker1_nonneg _)

lemma kers_smooth (s : ℝ) (x : Eu d) : Smooth fun y => kers s (x - y) :=
  contDiff_const.mul (ker1_smooth.comp ((contDiff_const.sub contDiff_id).const_smul s))

lemma lap_kers (hd : 3 ≤ d) (s : ℝ) (x y : Eu d) : -lap (fun y => kers s (x - y)) y = s ^ d * ptm (s • (x - y)) := by
  have h1 : Smooth fun y : Eu d => ker1 (s • (x - y)) := ker1_smooth.comp ((contDiff_const.sub contDiff_id).const_smul s)
  have h0 : Smooth fun _ : Eu d => (0 : ℝ) := contDiff_const
  have h2 := TD.lap_add h0 h1 (s ^ (d - 2)) y
  have h3 : lap (fun _ : Eu d => (0 : ℝ)) y = 0 := by
    have : ∀ i, pd i (fun _ : Eu d => (0 : ℝ)) = fun _ => 0 := fun i => by funext z; simp [pd]
    simp only [lap, this, Finset.sum_const_zero]
  simp only [zero_add, h3] at h2
  have e : s ^ d = s ^ (d - 2) * s ^ 2 := by rw [← pow_add]; congr 1; omega
  simp only [kers]
  rw [h2, lap_affine ker1_smooth, ptm, e]; ring

/-- **The equation tested with the difference of two smoothed kernels.** -/
lemma two_scales (hd : 3 ≤ d) {h : Eu d → ℝ} (hl : LocallyIntegrable h) {F : (Eu d → ℝ) → ℝ}
    (hF : ∀ η : Eu d → ℝ, Smooth η → HasCompactSupport η → ∫ x, h x * -lap η x = F η) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Eu d) :
    (∫ y, h y * (s ^ d * ptm (s • (x - y)))) - ∫ y, h y * (t ^ d * ptm (t • (x - y))) = F fun y => kers s (x - y) - kers t (x - y) := by
  have a1 : Smooth fun y => kers s (x - y) - kers t (x - y) := (kers_smooth s x).sub (kers_smooth t x)
  have a2 : HasCompactSupport fun y => kers s (x - y) - kers t (x - y) := by
    refine HasCompactSupport.intro (isCompact_closedBall x (max (1 / s) (1 / t))) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le, max_lt_iff, div_lt_iff₀' hs, div_lt_iff₀' ht] at hy
    rw [kers_eq hd hs hy.1.le, kers_eq hd ht hy.2.le, sub_self]
  have hi : ∀ {s : ℝ}, 0 < s → Integrable fun y => h y * (s ^ d * ptm (s • (x - y))) := fun {s} hs => by
    have b1 : Continuous fun y : Eu d => s ^ d * ptm (s • (x - y)) := continuous_const.mul (ptm_cont.comp (by fun_prop))
    have b2 : HasCompactSupport fun y : Eu d => s ^ d * ptm (s • (x - y)) := by
      refine HasCompactSupport.intro (isCompact_closedBall x (1 / s)) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le, div_lt_iff₀' hs] at hy
      rw [ptm_zero (by rwa [norm_smul, Real.norm_of_nonneg hs.le]), mul_zero]
    exact (hl.integrable_smul_left_of_hasCompactSupport b1 b2).congr (ae_of_all _ fun y => by simp [mul_comm])
  rw [← hF _ a1 a2, ← integral_sub (hi hs) (hi ht)]
  congr 1; funext y
  have e : lap (fun y => kers s (x - y) - kers t (x - y)) y = lap (fun y => kers s (x - y)) y - lap (fun y => kers t (x - y)) y := by
    have := TD.lap_add (kers_smooth s x) (kers_smooth t x) (-1) y
    simp only [neg_one_mul, ← sub_eq_add_neg] at this; exact this
  rw [e, ← lap_kers hd, ← lap_kers hd]; ring

end PartialCubeProfiles
