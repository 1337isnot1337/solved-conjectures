import Conjectures.PartialCubeProfiles.Var
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Weak gradients and continuously differentiable tests -/

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution

namespace PartialCubeProfiles

variable {d : ℕ}

lemma locInt_ball {f : Eu d → ℝ} (h : LocallyIntegrable f) (R : ℝ) : IntegrableOn f (Metric.ball 0 R) :=
  (h.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall

/-- Smoothing converges against continuous tests. -/
lemma mol_test {f : Eu d → ℝ} (h : LocallyIntegrable f) {g : Eu d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, g x * mol n volume f x) atTop (𝓝 (∫ x, g x * f x)) := by
  let g' : Eu d → ℝ := fun u => g (-u)
  have hg' : HasCompactSupport g' := hc.comp_homeomorph (Homeomorph.neg (Eu d))
  let J : Eu d → ℝ := f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g'
  have hJ : Continuous J := hg'.continuous_convolution_right _ h (hg.comp continuous_neg)
  have hJe : ∀ z, J (-z) = ∫ y, g (z + y) * f y := fun z => by
    simp only [J, convolution_def, ContinuousLinearMap.mul_apply', g']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [show -(-z - y) = z + y by abel, mul_comm]
  have l := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (kb_lim (d := d)) hJ 0
  have e0 : J 0 = ∫ y, g y * f y := by simpa using hJe 0
  rw [e0] at l
  refine l.congr fun n => ?_
  rw [(mol_fubini n (locInt_ball h) hg hc).2, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub]
  rw [hJe]; rfl

/-- Integration by parts for continuously differentiable tests. -/
lemma ibp_one {φ f : Eu d → ℝ} (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hf : Smooth f) (i : Fin d) :
    ∫ x, f x * pd i φ x = -∫ x, pd i f x * φ x := by
  have c1 : Continuous (pd i φ) := (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c2 := (pd_smooth hf i).continuous
  have h1 : HasCompactSupport (pd i φ) := hc.fderiv_apply ℝ (ev i)
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := ev i) ?_ ?_ ?_ (fun x _ => hf.diff x)
    fun x _ => h.differentiable one_ne_zero x
  · exact (c2.mul h.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul c1).integrable_of_hasCompactSupport h1.mul_left
  · exact (hf.continuous.mul h.continuous).integrable_of_hasCompactSupport hc.mul_left

/-- **Weak gradients may be tested with continuously differentiable functions.** -/
theorem WG.test_one {h : Eu d → ℝ} {G : Eu d → Eu d} (hh : LocallyIntegrable h) (hG : ∀ i, LocallyIntegrable fun x => G x i) (H : WG h G)
    {φ : Eu d → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (i : Fin d) : ∫ x, h x * pd i φ x = -∫ x, G x i * φ x := by
  have c1 : Continuous (pd i φ) := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c2 : HasCompactSupport (pd i φ) := hc.fderiv_apply ℝ (ev i)
  have l1 := mol_test hh c1 c2
  have l2 := (mol_test (hG i) hφ.continuous hc).neg
  have e : ∀ n, ∫ x, pd i φ x * mol n volume h x = -∫ x, φ x * mol n volume (fun x => G x i) x := fun n => by
    simp only [mul_comm (pd i φ _), mul_comm (φ _), ← mol_pd n hh H i]
    exact ibp_one hφ hc (mol_smooth n hh) i
  simp only [e] at l1
  simpa only [mul_comm] using tendsto_nhds_unique l1 l2

/-- The directional derivative in coordinates. -/
lemma fderiv_coord (φ : Eu d → ℝ) (x v : Eu d) : fderiv ℝ φ x v = ∑ i, v i * pd i φ x := by
  have h : v = ∑ i, v i • ev i := by
    ext j; simp [ev_apply]
  conv_lhs => rw [h]
  simp [pd]

end PartialCubeProfiles
