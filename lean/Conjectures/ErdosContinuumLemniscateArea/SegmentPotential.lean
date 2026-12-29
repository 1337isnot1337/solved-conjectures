import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A probability on a segment and its potential

We take mass from the arcsine law of `[-2 b, 2 b]` and put a point mass `m` at `b (r + 1 / r)`. The
potential has a closed form in the coordinate `z = b (w + 1 / w)`. Off the real line it is at most
zero only in a disc about the point mass.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The Poisson kernel of the unit disc for the point `r`, on the unit circle. -/
def kern (r θ : ℝ) : ℝ := poissonKernel 0 (r : ℂ) (circleMap 0 1 θ)

/-- The potential of the probability on the segment. -/
def segPot (b r m : ℝ) (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ θ in 0..2 * Real.pi, (1 - m * kern r θ) *
    Real.log ‖z - ((2 * b * Real.cos θ : ℝ) : ℂ)‖) + m * Real.log ‖z - ((b * (r + r⁻¹) : ℝ) : ℂ)‖

variable {b r m : ℝ}

lemma kern_eq (r θ : ℝ) : kern r θ = (1 - r ^ 2) / ‖circleMap 0 1 θ - r‖ ^ 2 := by
  simp [kern, poissonKernel]

lemma le_norm_circleMap_sub (hr : 0 < r) (θ : ℝ) :
    1 - r ≤ ‖circleMap 0 1 θ - r‖ := by
  have h := norm_sub_norm_le (circleMap 0 1 θ) (r : ℂ)
  rwa [norm_circleMap_zero, abs_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h

lemma continuous_kern (hr : 0 < r) (hr1 : r < 1) : Continuous (kern r) := by
  simp only [funext (kern_eq r)]
  refine continuous_const.div (((continuous_circleMap 0 1).sub continuous_const).norm.pow 2)
    fun θ => ?_
  have := le_norm_circleMap_sub hr θ
  exact pow_ne_zero _ (by linarith)

lemma mul_kern_le (hr : 0 < r) (hr1 : r < 1) (hm : m = (1 - r) / (1 + r)) (θ : ℝ) :
    m * kern r θ ≤ 1 := by
  have h := le_norm_circleMap_sub hr θ
  have h1 : (1 - r) ^ 2 ≤ ‖circleMap 0 1 θ - r‖ ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have h2 : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                  positivity
  rw [kern_eq, hm, ← mul_div_assoc, div_le_one (h2.trans_le h1)]
  refine le_trans (le_of_eq ?_) h1
  field_simp; ring

/-- The Joukowski factorization on the unit circle. -/
lemma log_joukowski (hb : 0 < b) {w : ℂ} (hw : 1 < ‖w‖) (θ : ℝ) :
    Real.log ‖(b : ℂ) * (w + w⁻¹) - ((2 * b * Real.cos θ : ℝ) : ℂ)‖ =
      Real.log b + Real.log ‖w‖ + (Real.log ‖1 - circleMap 0 1 θ * w⁻¹‖ +
        Real.log ‖1 - circleMap 0 1 θ * (conj w)⁻¹‖) := by
  set ζ := circleMap 0 1 θ with hζ
  have hζ1 : ‖ζ‖ = 1 := by simp [hζ]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by rw [hζ1]; exact one_pos)
  have h1 : ((2 * b * Real.cos θ : ℝ) : ℂ) = b * (ζ + ζ⁻¹) := by
    rw [Complex.inv_eq_conj hζ1, Complex.add_conj]
    have : ζ.re = Real.cos θ := by simp [hζ, circleMap]
    rw [this]; push_cast; ring
  have h2 : (b : ℂ) * (w + w⁻¹) - b * (ζ + ζ⁻¹) = b * w * ((1 - ζ * w⁻¹) * (1 - ζ⁻¹ * w⁻¹)) := by
    field_simp; ring
  have h3 : ‖1 - ζ⁻¹ * w⁻¹‖ = ‖1 - ζ * (conj w)⁻¹‖ := by
    rw [Complex.inv_eq_conj hζ1, ← Complex.norm_conj]; simp
  have ne : ∀ u : ℂ, ‖u‖ = ‖w‖ → ‖1 - ζ * u⁻¹‖ ≠ 0 := fun u hu h0 => by
    have h4 : ζ * u⁻¹ = 1 := (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    have h5 := congrArg norm h4
    rw [norm_mul, hζ1, one_mul, norm_inv, hu, norm_one] at h5
    linarith [inv_lt_one_of_one_lt₀ hw]
  have ne1 := ne w rfl
  have ne2 := ne (conj w) (Complex.norm_conj w)
  rw [h1, h2, norm_mul, norm_mul, norm_mul, h3, Complex.norm_real, Real.norm_of_nonneg hb.le,
    Real.log_mul (by positivity) (mul_ne_zero ne1 ne2), Real.log_mul hb.ne' (by positivity),
    Real.log_mul ne1 ne2]

/-- The closed form of the potential. -/
theorem segPot_eq (hb : 0 < b) (hr : 0 < r) (hr1 : r < 1) {w : ℂ} (hw : 1 < ‖w‖)
    (hwr : 1 - r * w ≠ 0) :
    segPot b r m (b * (w + w⁻¹)) = Real.log b - m * Real.log r + Real.log ‖w‖ -
      m * (Real.log ‖w - r‖ - Real.log ‖1 - r * w‖) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  set φ : ℂ → ℝ := fun ζ => Real.log b + Real.log ‖w‖ + (Real.log ‖1 - ζ * w⁻¹‖ +
    Real.log ‖1 - ζ * (conj w)⁻¹‖) with hφ
  have hH : ∀ u : ℂ, 1 < ‖u‖ → InnerProductSpace.HarmonicOnNhd
      (fun ζ : ℂ => Real.log ‖1 - ζ * u⁻¹‖) (closedBall 0 1) := by
    intro u hu ζ hζ
    refine AnalyticAt.harmonicAt_log_norm (by fun_prop) fun h0 => ?_
    have h5 := congrArg norm (sub_eq_zero.1 h0)
    have h6 : ‖ζ‖ ≤ 1 := by simpa using hζ
    have h7 : ‖u‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have h8 : 0 < ‖u‖⁻¹ := inv_pos.2 (by linarith)
    rw [norm_mul, norm_one, norm_inv] at h5
    nlinarith
  have hφH : InnerProductSpace.HarmonicOnNhd φ (closedBall 0 1) :=
    (InnerProductSpace.harmonicOnNhd_const _).add ((hH w hw).add (hH (conj w)
      (by rwa [Complex.norm_conj])))
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by simp [abs_of_pos hr, hr1]
  have h1 : Real.circleAverage φ 0 1 = φ 0 :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_one])
  have h2 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hφH hrb
  have hφc : Continuous fun θ : ℝ => φ (circleMap 0 1 θ) := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact (hφH _ (by simp)).1.continuousAt.comp (continuous_circleMap 0 1).continuousAt
  have h3 : ∫ θ in 0..2 * Real.pi, (1 - m * kern r θ) *
      Real.log ‖(b : ℂ) * (w + w⁻¹) - ((2 * b * Real.cos θ : ℝ) : ℂ)‖ =
      (∫ θ in 0..2 * Real.pi, φ (circleMap 0 1 θ)) -
        m * ∫ θ in 0..2 * Real.pi, (poissonKernel 0 (r : ℂ) • φ) (circleMap 0 1 θ) := by
    have hi : IntervalIntegrable (fun θ => m * (poissonKernel 0 (r : ℂ) • φ) (circleMap 0 1 θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((continuous_kern hr hr1).mul hφc)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hφc.intervalIntegrable _ _) hi]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [log_joukowski hb hw, hφ, Pi.smul_apply', smul_eq_mul, kern]
    ring
  rw [Real.circleAverage, smul_eq_mul] at h1 h2
  have h4 : ‖1 - (r : ℂ) * (conj w)⁻¹‖ = ‖1 - (r : ℂ) * w⁻¹‖ := by
    rw [← Complex.norm_conj]; simp
  have h5 : ‖1 - (r : ℂ) * w⁻¹‖ = ‖w - r‖ / ‖w‖ := by
    rw [← norm_div]; congr 1; field_simp
  have hwr' : 0 < ‖w - r‖ := by
    have := norm_sub_norm_le w (r : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at this
    linarith
  have h6 : ‖(b : ℂ) * (w + w⁻¹) - ((b * (r + r⁻¹) : ℝ) : ℂ)‖ =
      b * (‖w - r‖ * ‖1 - r * w‖) / (r * ‖w‖) := by
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (b : ℂ) * (w + w⁻¹) - ((b * (r + r⁻¹) : ℝ) : ℂ) =
        -(b * ((w - r) * (1 - r * w)) / (r * w)) := by
      push_cast; field_simp; ring
    rw [this, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hr.le]
  have hw' : 0 < ‖w‖ := by linarith
  have hn : 0 < ‖1 - r * w‖ := norm_pos_iff.2 hwr
  have h7 : φ 0 = Real.log b + Real.log ‖w‖ := by simp [hφ]
  have h8 : φ r = Real.log b + Real.log ‖w‖ + 2 * (Real.log ‖w - r‖ - Real.log ‖w‖) := by
    simp only [hφ, h4, h5]
    rw [Real.log_div hwr'.ne' hw'.ne']; ring
  rw [segPot, h3, mul_sub, h1, mul_left_comm, h2, h6, h7, h8, Real.log_div (by positivity)
    (by positivity), Real.log_mul hb.ne' (by positivity), Real.log_mul hwr'.ne' hn.ne',
    Real.log_mul hr.ne' hw'.ne']
  ring

/-- Every point off the real line is `b (w + 1 / w)` with `|w| > 1`. -/
lemma exists_joukowski (hb : 0 < b) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ w : ℂ, 1 < ‖w‖ ∧ z = b * (w + w⁻¹) := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = (z / b) ^ 2 - 4 :=
    ⟨_, Complex.cpow_nat_inv_pow ((z / b) ^ 2 - 4) two_ne_zero⟩
  set w := (z / b + s) / 2 with hwd
  have h1 : w * (z / b - w) = 1 := by
    have : w * (z / b - w) = ((z / b) ^ 2 - s ^ 2) / 4 := by rw [hwd]; ring
    rw [this, hs]; ring
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  have h2 : z / b = w + w⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right h1]; ring
  have h3 : z = b * (w + w⁻¹) := by rw [← h2]; field_simp
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · refine ⟨w⁻¹, ?_, by rw [inv_inv, add_comm w⁻¹ w]; exact h3⟩
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hw0)).2 h
  · refine absurd ?_ hz
    rw [h3, Complex.inv_eq_conj h, Complex.add_conj]
    simp
  · exact ⟨w, h, h3⟩

lemma sinh_mul_ge {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) : k * Real.sinh t ≤ Real.sinh (k * t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.sinh (k * x) - k * Real.sinh x)
      (Real.cosh (k * x) * k - k * Real.cosh x) x := fun x => by
    have h1 := (Real.hasDerivAt_sinh (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    rw [mul_one] at h1
    exact h1.sub ((Real.hasDerivAt_sinh x).const_mul k)
  have hmono : MonotoneOn (fun x => Real.sinh (k * x) - k * Real.sinh x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hd x).deriv]
    have : Real.cosh x ≤ Real.cosh (k * x) := by
      rw [Real.cosh_le_cosh, abs_of_pos hx0, abs_of_pos (by positivity)]; nlinarith
    nlinarith
  have := hmono (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) ht ht
  simp only [mul_zero, Real.sinh_zero, sub_zero] at this
  linarith

/-- **Confinement.** Off the real line the nonpositive set of the potential is a subset of a disc
about the point mass. -/
theorem segPot_confine (hb : 0 < b) (hr : 0 < r) (hr1 : r < 1) (hm : 0 < m) (hm1 : m ≤ 1)
    (hβ : 0 ≤ Real.log b - m * Real.log r) {z : ℂ} (hz : z.im ≠ 0) (hU : segPot b r m z ≤ 0) :
    ‖z - ((b * (r + r⁻¹) : ℝ) : ℂ)‖ ≤
      b * m * (r⁻¹ - r) / Real.cosh ((Real.log b - m * Real.log r) / m) := by
  obtain ⟨w, hw, rfl⟩ := exists_joukowski hb hz
  have hw' : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 hw'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hwr : 1 - r * w ≠ 0 := by
    intro h0
    have h1 : w = ((r⁻¹ : ℝ) : ℂ) := by
      push_cast; exact eq_inv_of_mul_eq_one_right (sub_eq_zero.1 h0).symm
    apply hz
    rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [segPot_eq hb hr hr1 hw hwr] at hU
  set β := Real.log b - m * Real.log r with hβd
  set A := ‖w - r‖ with hA
  set B := ‖1 - r * w‖ with hB
  set u := Real.log ‖w‖ with hu
  have hB0 : 0 < B := norm_pos_iff.2 hwr
  have hA0 : 0 < A := by
    have := norm_sub_norm_le w (r : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at this
    linarith
  have hu0 : 0 < u := Real.log_pos hw
  have hk : 1 ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have hg : β / m + 1 / m * u ≤ Real.log A - Real.log B := by
    rw [show β / m + 1 / m * u = (β + u) / m by ring, div_le_iff₀ hm]; linarith
  -- the difference of the squares
  have hsq : A ^ 2 - B ^ 2 = (‖w‖ ^ 2 - 1) * (1 - r ^ 2) := by
    rw [hA, hB, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hsinh : ∀ {p : ℝ}, 0 < p → Real.sinh (Real.log p) = (p ^ 2 - 1) / (2 * p) := fun hp => by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp]; field_simp
  have h1 : Real.sinh (Real.log A - Real.log B) = (A ^ 2 - B ^ 2) / (2 * A * B) := by
    rw [← Real.log_div hA0.ne' hB0.ne', hsinh (by positivity)]; field_simp
  have h2 : Real.cosh (β / m) * (1 / m * Real.sinh u) ≤ Real.sinh (Real.log A - Real.log B) := by
    refine le_trans ?_ (Real.sinh_le_sinh.2 hg)
    rw [Real.sinh_add]
    have h3 := sinh_mul_ge hk hu0.le
    have h4 : 0 ≤ Real.sinh (β / m) * Real.cosh (1 / m * u) :=
      mul_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.cosh_pos (β / m)).le
    linarith
  have h6 : ‖(b : ℂ) * (w + w⁻¹) - ((b * (r + r⁻¹) : ℝ) : ℂ)‖ = b * (A * B) / (r * ‖w‖) := by
    have : (b : ℂ) * (w + w⁻¹) - ((b * (r + r⁻¹) : ℝ) : ℂ) =
        -(b * ((w - r) * (1 - r * w)) / (r * w)) := by
      push_cast; field_simp; ring
    rw [this, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hr.le]
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu0
  rw [h1, hsq, hu, hsinh hw'] at h2
  rw [h6]
  have hC := Real.cosh_pos (β / m)
  rw [le_div_iff₀ hC]
  have h7 : 0 < ‖w‖ ^ 2 - 1 := by nlinarith
  rw [show Real.cosh (β / m) * (1 / m * ((‖w‖ ^ 2 - 1) / (2 * ‖w‖))) =
    (‖w‖ ^ 2 - 1) * (Real.cosh (β / m) / (m * (2 * ‖w‖))) by field_simp, mul_div_assoc,
    mul_le_mul_iff_right₀ h7, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h8 : b * m * (r⁻¹ - r) * (r * ‖w‖) = b * (m * ‖w‖ * (1 - r ^ 2)) := by field_simp
  rw [h8, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  linarith

end

end ErdosContinuumLemniscateArea
