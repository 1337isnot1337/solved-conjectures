import Conjectures.GrinshpanUnivalentDisk
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dirichlet energy in a circular annulus

For an injective holomorphic self-map T of the disk, the integral of
|T′|² is the area of the image. On an annulus with inner radius at least
1/2 we can drop the radial Jacobian at a cost of a factor of two.
-/

namespace Grinshpan.Flow.Radial.Loewner.DiskMap
open Metric Set MeasureTheory
open scoped Topology ENNReal Real
noncomputable section

variable {f : ℂ → ℂ} {s R : ℝ}

private def realMult (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ

private theorem jacobian (a : ℂ) : (realMult a).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two,← Complex.normSq_eq_norm_sq]
  simp [realMult,LinearMap.toMatrix_apply,Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr,Complex.normSq_apply]

theorem energy (h : DiskMap f 1) (hd : MapsTo f (ball 0 1) (ball 0 1)) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (‖deriv f z‖^2)) ≤ volume (ball (0:ℂ) 1) := by
  have hder : ∀ z ∈ ball (0:ℂ) 1, HasFDerivWithinAt f (realMult (deriv f z)) (ball 0 1) z :=
    fun _ hz => (((h.hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt
      ).restrictScalars ℝ).hasFDerivWithinAt
  have ht := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    hder h.inj (fun _ => 1)
  simp only [jacobian,abs_of_nonneg (sq_nonneg (_:ℝ)),mul_one,setLIntegral_one] at ht
  rw [← ht]
  exact measure_mono hd.image_subset

def rim (p : ℝ × ℝ) := circleMap 0 p.1 p.2

theorem rim_polar (p : ℝ × ℝ) : rim p = Complex.polarCoord.symm p := by
  simp [rim,circleMap_zero,Complex.exp_mul_I]

theorem rim_continuous : Continuous rim := by
  unfold rim circleMap
  fun_prop

theorem rim_maps (hs : 1/2 ≤ s) (hR : R < 1) {t : Set ℝ} :
    MapsTo rim (Icc s R ×ˢ t) (ball 0 1) := by
  intro p hp
  rw [mem_ball_zero_iff,rim,norm_circleMap_zero,abs_of_nonneg (by linarith [hp.1.1] : 0 ≤ p.1)]
  exact hp.1.2.trans_lt hR

theorem rim_integrable (h : DiskMap f 1) (hs : 1/2 ≤ s) (hR : R < 1) (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => ‖deriv f (rim p)‖^n)
      ((volume.restrict (Icc s R)).prod (volume.restrict (Icc (-π) π))) := by
  rw [Measure.prod_restrict,← Measure.volume_eq_prod,← IntegrableOn]
  have hc : ContinuousOn (deriv f) (ball 0 1) :=
    fun _ hz => (h.hol.analyticAt (isOpen_ball.mem_nhds hz)).deriv.continuousAt.continuousWithinAt
  exact ((hc.comp rim_continuous.continuousOn (rim_maps hs hR)).norm.pow n).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

private theorem annular_lintegral (h : DiskMap f 1) (hd : MapsTo f (ball 0 1) (ball 0 1))
    (hs : 1/2 ≤ s) (hR : R < 1) :
    (∫⁻ p in Ioo s R ×ˢ Ioo (-π) π, ENNReal.ofReal (‖deriv f (rim p)‖^2)) ≤
      2 * volume (ball (0:ℂ) 1) := by
  let Ψ := (ball (0:ℂ) 1).indicator (fun z => ENNReal.ofReal (‖deriv f z‖^2))
  have hb : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      Ψ (Complex.polarCoord.symm p)) ≤ volume (ball (0:ℂ) 1) := by
    rw [Complex.lintegral_comp_polarCoord_symm]
    unfold Ψ
    rw [lintegral_indicator measurableSet_ball]
    exact h.energy hd
  have hu : Ioo s R ×ˢ Ioo (-π) π ⊆ polarCoord.target :=
    fun _ hp => ⟨by exact lt_trans (by linarith : 0 < s) hp.1.1,hp.2⟩
  have hv := (lintegral_mono_set hu).trans hb
  refine le_trans ?_ (mul_le_mul_right hv 2)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  have hx : rim p ∈ ball 0 1 := rim_maps hs hR (t:=Ioo (-π) π)
    ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  rw [← rim_polar,show Ψ (rim p) = _ from indicator_of_mem hx _,smul_eq_mul,← mul_assoc]
  refine le_mul_of_one_le_left' (by
    rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),ENNReal.one_le_ofReal]
    linarith [hp.1.1])

theorem annular_energy (h : DiskMap f 1) (hd : MapsTo f (ball 0 1) (ball 0 1))
    (hs : 1/2 ≤ s) (hR : R < 1) :
    (∫ θ in Icc (-π) π, ∫ t in Icc s R, ‖deriv f (circleMap 0 t θ)‖^2) ≤
      2 * volume.real (ball (0:ℂ) 1) := by
  have hu := h.rim_integrable hs hR 2
  refine (integral_prod_symm _ hu).symm.trans_le ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hu.aestronglyMeasurable,
    Measure.prod_restrict,← Measure.restrict_congr_set
      (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc),← Measure.volume_eq_prod]
  simpa [ENNReal.toReal_mul,Measure.real] using
    ENNReal.toReal_mono (by finiteness) (h.annular_lintegral hd hs hR)

end
end Grinshpan.Flow.Radial.Loewner.DiskMap
