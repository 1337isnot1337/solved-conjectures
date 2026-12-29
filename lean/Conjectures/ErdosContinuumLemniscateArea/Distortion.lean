import Conjectures.DurenTauberianCoefficients.Transform
import Conjectures.DurenTauberianCoefficients.Growth
import Mathlib.Analysis.Complex.Schwarz

/-!
# Distortion estimates in the class `S`

The bounds `|f z| ≤ |z| / (1 - |z|)²`, `|z| / 4 ≤ |f z|` and `(1 - |z|) / 8 ≤ |f' z|`. They follow
from the coefficient bound and the quarter theorem. The constants are not the best ones.
-/

open Metric Set Function DurenTauberianCoefficients

namespace ErdosContinuumLemniscateArea

variable {f : ℂ → ℂ}

theorem norm_le_growth (h : IsS f) {z : ℂ} (hz : ‖z‖ < 1) : ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := ‖z‖) (by simpa using hz)
  refine (ser_coef h.hol z (by simpa using hz)).norm_le_of_bounded h1 fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h.norm_coef_le n) (by positivity)

theorem growth_lower (h : IsS f) {z : ℂ} (hz : ‖z‖ < 1) : ‖z‖ / 4 ≤ ‖f z‖ := by
  by_cases hf : 1 / 4 ≤ ‖f z‖
  · linarith
  push Not at hf
  have hD : Grinshpan.Flow.Radial.Loewner.DiskMap f 1 := ⟨h.hol, h.inj⟩
  have hsub : ball (0 : ℂ) (1 / 4) ⊆ f '' ball 0 1 := by
    intro w hw
    by_contra hcon
    have := h.quarter (w := w) fun z hz hzw => hcon ⟨z, hz, hzw⟩
    rw [mem_ball_zero_iff] at hw
    linarith
  set g := invFunOn f (ball 0 1) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 (1 / 4)) := hD.inverse.mono hsub
  have hgm : MapsTo g (ball 0 (1 / 4)) (closedBall 0 1) := fun w hw =>
    ball_subset_closedBall (invFunOn_mem (hsub hw))
  have hg0 : g 0 = 0 := by
    have := h.inj.leftInvOn_invFunOn (mem_ball_self (x := (0 : ℂ)) one_pos)
    rwa [h.zero] at this
  have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hgz : g (f z) = z := h.inj.leftInvOn_invFunOn hzb
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd (by rwa [hg0])
    (show f z ∈ ball (0 : ℂ) (1 / 4) by simpa using hf)
  rw [hgz, hg0, dist_zero_right, dist_zero_right] at this
  linarith

/-- The class `S` is invariant under rotations. -/
theorem isS_rotate (h : IsS f) {c : ℂ} (hc : ‖c‖ = 1) : IsS fun z => c⁻¹ * f (c * z) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, c * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_mul, hc, one_mul]
  have hd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => c⁻¹ * f (c * z)) (deriv f (c * z)) z := by
    intro z hz
    have h1 := (h.hol.differentiableAt (isOpen_ball.mem_nhds (hmap z hz))).hasDerivAt
    have h2 := (h1.comp z ((hasDerivAt_id z).const_mul c)).const_mul c⁻¹
    refine h2.congr_deriv ?_
    field_simp
  refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, fun x hx y hy hxy => ?_,
    by simp [h.zero], ?_⟩
  · exact mul_left_cancel₀ hc0 (h.inj (hmap x hx) (hmap y hy)
      (mul_left_cancel₀ (inv_ne_zero hc0) hxy))
  · rw [(hd 0 (mem_ball_self one_pos)).deriv, mul_zero, h.one]

theorem deriv_lower (h : IsS f) {z : ℂ} (hz : ‖z‖ < 1) : (1 - ‖z‖) / 8 ≤ ‖deriv f z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [h.one]; norm_num
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz0
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set c : ℂ := z / r with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← hr, div_self hr0.ne']
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hcr : c * r = z := by rw [hc]; field_simp
  have hF := isS_rotate h hc1
  have hdF : deriv (fun z => c⁻¹ * f (c * z)) (r : ℂ) = deriv f z := by
    have h1 := (h.hol.differentiableAt (isOpen_ball.mem_nhds
      (show c * (r : ℂ) ∈ ball (0 : ℂ) 1 by rw [hcr]; simpa using hz))).hasDerivAt
    have h2 := ((h1.comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).const_mul c)).const_mul c⁻¹)
    refine (h2.congr_deriv ?_).deriv
    rw [hcr]; field_simp
  have hG := hF.transform hr0.le hz
  have hm : mob r (-(r : ℂ)) = 0 := by simp [mob]
  have h1 := norm_le_growth hG (z := -(r : ℂ))
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hz)
  simp only [hdF, hm, mul_zero, h.zero, zero_sub, hcr] at h1
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_div, norm_neg, norm_mul,
    norm_inv, hc1, inv_one, one_mul, norm_mul] at h1
  have h2 : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
    have : (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hd0 : 0 < ‖deriv f z‖ := norm_pos_iff.2
    ((Grinshpan.Flow.Radial.Loewner.DiskMap.mk h.hol h.inj).regular (by simpa using hz))
  have h3 := growth_lower h hz
  rw [← hr] at h3
  have h4 : 0 < 1 - r := by linarith
  rw [h2, div_le_div_iff₀ (mul_pos (by nlinarith) hd0) (by positivity)] at h1
  have h5 : r / 4 * (1 - r) ^ 2 ≤ r * ((1 - r ^ 2) * ‖deriv f z‖) :=
    (mul_le_mul_of_nonneg_right h3 (by positivity)).trans h1
  have h6 : (1 - r) * r * (1 - r) ≤ (1 - r) * r * (4 * (1 + r) * ‖deriv f z‖) := by linarith
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  nlinarith

end ErdosContinuumLemniscateArea
