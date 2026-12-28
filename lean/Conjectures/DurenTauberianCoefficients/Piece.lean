import Conjectures.DurenTauberianCoefficients.Transform
import Conjectures.DurenTauberianCoefficients.Exponential
import Conjectures.DurenTauberianCoefficients.Annulus
import Conjectures.DurenTauberianCoefficients.Average
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# One dyadic piece of the thin ring

On the part of the ring `1 - 2/n < |z| < 1 - 1/n` where `s < |1-z| ≤ 2s`, the derivative of `f` is
compared with that of a multiple of the Koebe function by the change of variables
`ζ = (z-ρ)/(1-ρz)`, `ρ = 1 - s`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-! ### Integrals over annuli -/

private theorem cauchy_schwarz {S : Set ℂ} {a b : ℂ → ℂ}
    (ha : AEMeasurable (fun z => ‖a z‖ₑ) (volume.restrict S))
    (hb : AEMeasurable (fun z => ‖b z‖ₑ) (volume.restrict S)) {X Y : ℝ}
    (hA : ∫⁻ z in S, ‖a z‖ₑ ^ 2 ≤ ENNReal.ofReal X) (hB : ∫⁻ z in S, ‖b z‖ₑ ^ 2 ≤ ENNReal.ofReal Y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∫⁻ z in S, ‖a z‖ₑ * ‖b z‖ₑ ≤ ENNReal.ofReal (Real.sqrt X * Real.sqrt Y) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two ha hb
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hX (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg hY (by norm_num)]
  gcongr

private theorem annulus_subset (u : ℝ) : annulus u ⊆ ball 0 1 := fun z hz => by
  rw [mem_ball_zero_iff]; exact hz.2

private theorem ser_one : Ser (fun n => if n = 0 then 1 else 0) (fun _ => 1) := fun z _ => by
  have h5 := hasSum_single (f := fun n => (if n = 0 then (1 : ℂ) else 0) * z ^ n) 0
    (fun n hn => by simp [hn])
  rwa [ite_eq_left rfl, pow_zero, mul_one] at h5

private theorem lintegral_annulus_one (u : ℝ) :
    ∫⁻ z in annulus u, ‖(fun _ : ℂ => (1 : ℂ)) z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.pi * 1 * (1 - u)) := by
  refine lintegral_annulus_sq_le ser_one (fun N => ?_) u
  have : ∀ n ∈ Finset.range N, ‖(if n = 0 then (1 : ℂ) else 0)‖ ^ 2 = if n = 0 then (1 : ℝ) else 0 := by
    intro n _; split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs <;> norm_num

private theorem area_annulus_le (u : ℝ) : volume (annulus u) ≤ ENNReal.ofReal (2 * Real.pi * (1 - u)) := by
  simpa using lintegral_annulus_one u

variable {g : ℂ → ℂ} {E C₀ : ℝ}

/-- The two estimates (5) of the proof, added. -/
theorem lintegral_exp_le (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ E) (hC : E ≤ C₀)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫⁻ z in annulus u, (‖Complex.exp (g z) - 1‖ₑ + ‖deriv g z * Complex.exp (g z)‖ₑ) ≤
      ENNReal.ofReal (4 * Real.pi * Real.exp C₀ * Real.sqrt E * Real.sqrt (1 - u)) := by
  have hpi := Real.pi_pos
  have hE0 : 0 ≤ E := by simpa using hE 0
  have hv : 0 ≤ 1 - u := by linarith
  have hexp := exp_differentiableOn hg
  have hdiff : DifferentiableOn ℂ (fun z => Complex.exp (g z) - 1) (ball 0 1) := hexp.sub_const 1
  have meas {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) :
      AEMeasurable (fun z => ‖φ z‖ₑ) (volume.restrict (annulus u)) :=
    ((hφ.continuousOn.mono (annulus_subset u)).enorm).aemeasurable (measurableSet_annulus u)
  have e1 : Real.exp E - 1 ≤ E * Real.exp C₀ := by
    have a1 : 1 - E ≤ Real.exp (-E) := by linarith [Real.add_one_le_exp (-E)]
    have a2 : Real.exp E * Real.exp (-E) = 1 := by rw [← Real.exp_add]; simp
    have a3 := mul_le_mul_of_nonneg_left a1 (Real.exp_pos E).le
    have a4 : E * Real.exp E ≤ E * Real.exp C₀ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hC) hE0
    nlinarith
  have e2 : 1 ≤ Real.exp C₀ := Real.one_le_exp (hE0.trans hC)
  have h1 := lintegral_annulus_sq_le (ser_coef hdiff)
    (fun N => (sum_sq_coef_exp_sub_one_le hg h0 hE N).trans e1) u
  have h2 := lintegral_annulus_sq_le (ser_coef hexp)
    (fun N => (sum_sq_coef_exp_le hg h0 hE N).trans (Real.exp_le_exp.2 hC)) u
  have h3 : ∫⁻ z in annulus u, ‖deriv g z‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.pi * E) :=
    (lintegral_mono_set (show annulus u ⊆ annulus 0 from fun z hz => ⟨norm_nonneg z, hz.2⟩)).trans
      (lintegral_deriv_sq_le hg hE)
  have i1 := cauchy_schwarz (meas (differentiableOn_const (1 : ℂ))) (meas hdiff)
    (lintegral_annulus_one u) h1 (by positivity) (by positivity)
  have i2 := cauchy_schwarz (meas (deriv_differentiableOn hg)) (meas hexp) h3 h2
    (by positivity) (by positivity)
  rw [lintegral_add_left' (meas hdiff)]
  simp only [enorm_one, one_mul] at i1
  simp only [enorm_mul]
  refine (add_le_add i1 i2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have s1 : Real.sqrt (1 - u) ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by linarith⟩
  have s2 : Real.sqrt (Real.exp C₀) ≤ Real.exp C₀ := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have b1 : Real.sqrt (2 * Real.pi * 1 * (1 - u)) * Real.sqrt (2 * Real.pi * (E * Real.exp C₀) * (1 - u)) =
      2 * Real.pi * (1 - u) * (Real.sqrt E * Real.sqrt (Real.exp C₀)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hE0,
      show 2 * Real.pi * 1 * (1 - u) * (2 * Real.pi * (E * Real.exp C₀) * (1 - u)) =
        (2 * Real.pi * (1 - u)) ^ 2 * (E * Real.exp C₀) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have b2 : Real.sqrt (Real.pi * E) * Real.sqrt (2 * Real.pi * Real.exp C₀ * (1 - u)) ≤
      2 * Real.pi * (Real.sqrt E * Real.sqrt (Real.exp C₀) * Real.sqrt (1 - u)) := by
    rw [← Real.sqrt_mul hE0, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : 0 ≤ Real.pi ^ 2 * (E * Real.exp C₀ * (1 - u)) := by positivity
    nlinarith
  rw [b1]
  have b3 : 1 - u ≤ Real.sqrt (1 - u) := by
    calc 1 - u = Real.sqrt (1 - u) * Real.sqrt (1 - u) := (Real.mul_self_sqrt hv).symm
      _ ≤ Real.sqrt (1 - u) * 1 := mul_le_mul_of_nonneg_left s1 (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have b4 : 2 * Real.pi * (1 - u) * (Real.sqrt E * Real.sqrt (Real.exp C₀)) ≤
      2 * Real.pi * Real.sqrt (1 - u) * (Real.sqrt E * Real.exp C₀) := by gcongr
  have b5 : 2 * Real.pi * (Real.sqrt E * Real.sqrt (Real.exp C₀) * Real.sqrt (1 - u)) ≤
      2 * Real.pi * (Real.sqrt E * Real.exp C₀ * Real.sqrt (1 - u)) := by gcongr
  linarith

/-! ### The change of variables -/

private def realMult (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ

private theorem jacobian (a : ℂ) : (realMult a).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two, ← Complex.normSq_eq_norm_sq]
  simp [realMult, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Complex.normSq_apply]

theorem hasDerivAt_mobInv {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (mobInv ρ) ((1 - (ρ : ℂ) ^ 2) / (1 - ρ * z) ^ 2) z := by
  have h2 := mobInv_den h0 h1 hz
  have := ((hasDerivAt_id' z).sub_const (ρ : ℂ)).div
    (((hasDerivAt_id' z).const_mul (ρ : ℂ)).const_sub 1) h2
  refine HasDerivAt.congr_deriv (f := mobInv ρ) this ?_
  congr 1; ring

/-- Integrals over a part of the disc, transported by the disc automorphism. -/
theorem lintegral_mobInv_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {P T : Set ℂ} (hP : MeasurableSet P)
    (hPb : P ⊆ ball 0 1) (hT : MapsTo (mobInv ρ) P T) (Q : ℂ → ℝ≥0∞) :
    ∫⁻ z in P, ENNReal.ofReal (‖(1 - (ρ : ℂ) ^ 2) / (1 - ρ * z) ^ 2‖ ^ 2) * Q (mobInv ρ z) ≤
      ∫⁻ z in T, Q z := by
  have hder : ∀ z ∈ P, HasFDerivWithinAt (mobInv ρ)
      (realMult ((1 - (ρ : ℂ) ^ 2) / (1 - ρ * z) ^ 2)) P z := fun z hz =>
    ((hasDerivAt_mobInv h0 h1 (hPb hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn (mobInv ρ) P := fun x hx y hy hxy => by
    rw [← mob_mobInv h0 h1 (hPb hx), ← mob_mobInv h0 h1 (hPb hy), hxy]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP hder hinj Q
  simp only [jacobian, abs_pow, abs_norm] at h
  rw [← h]
  exact lintegral_mono_set hT.image_subset

theorem hasDerivAt_koebe {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt koebe ((1 + z) / (1 - z) ^ 3) z := by
  have h1 := one_sub_ne_zero hz
  have h2 : HasDerivAt (fun w : ℂ => (1 - w) ^ 2) (-(2 * (1 - z))) z :=
    HasDerivAt.congr_deriv (((hasDerivAt_id' z).const_sub 1).fun_pow 2) (by push_cast; ring)
  have := (hasDerivAt_id' z).div h2 (pow_ne_zero 2 h1)
  refine HasDerivAt.congr_deriv (f := koebe) this ?_
  field_simp
  ring

/-- The part of the thin ring at the distance between `s` and `2s` from `1`. -/
def piece (n : ℕ) (s : ℝ) : Set ℂ := thinRing n ∩ {z | s < ‖1 - z‖ ∧ ‖1 - z‖ ≤ 2 * s}

theorem measurableSet_piece (n : ℕ) (s : ℝ) : MeasurableSet (piece n s) := by
  refine (isOpen_thinRing n).measurableSet.inter ?_
  have hm : Measurable fun z : ℂ => ‖1 - z‖ := by fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

variable {f : ℂ → ℂ} {lam Λ : ℂ} {n : ℕ} {s τ : ℝ}

private theorem den_bounds (hs0 : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : ‖z‖ < 1)
    (h2 : ‖1 - z‖ ≤ 2 * s) :
    s ≤ ‖1 - ((1 - s : ℝ) : ℂ) * z‖ ∧ ‖1 - ((1 - s : ℝ) : ℂ) * z‖ ≤ 3 * s := by
  have he : 1 - ((1 - s : ℝ) : ℂ) * z = (s : ℂ) + ((1 - s : ℝ) : ℂ) * (1 - z) := by push_cast; ring
  have hre : 0 ≤ (1 - z).re := by
    have := (Complex.abs_re_le_norm z).trans hz.le
    simp; linarith [le_abs_self z.re]
  rw [he]
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (1 - z)]

private theorem image_annulus (hs0 : 0 < s) (hs1 : s ≤ 1) (hn : 4 ≤ n) {z : ℂ}
    (hz : z ∈ piece n s) :
    mobInv (1 - s) z ∈ annulus (max 0 (1 - 8 / (n * s))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hz1 : ‖z‖ < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith [hz.1.2]
  have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using hz1
  have h0 : 0 ≤ 1 - s := by linarith
  have h1 : 1 - s < 1 := by linarith
  have hm := mobInv_mem h0 h1 hzb
  have hm1 : ‖mobInv (1 - s) z‖ < 1 := by simpa using hm
  refine ⟨max_le (norm_nonneg _) ?_, hm1⟩
  have hd := (den_bounds hs0 hs1 hz1 hz.2.2).1
  have hdpos : 0 < ‖1 - ((1 - s : ℝ) : ℂ) * z‖ := hs0.trans_le hd
  have h3 : ‖1 - ((1 - s : ℝ) : ℂ) * z‖ ^ 2 - ‖z - ((1 - s : ℝ) : ℂ)‖ ^ 2 =
      (1 - (1 - s) ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have h4 : 1 - ‖mobInv (1 - s) z‖ ^ 2 =
      (1 - (1 - s) ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ((1 - s : ℝ) : ℂ) * z‖ ^ 2 := by
    rw [mobInv, norm_div, div_pow, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    linarith
  have h5 : 1 - ‖z‖ ^ 2 ≤ 4 / n := by
    have a1 := hz.1.1
    have a2 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    have a3 : 4 / (n : ℝ) = 2 * (2 / n) := by ring
    linarith
  have h6 : 1 - ‖mobInv (1 - s) z‖ ^ 2 ≤ 8 / (n * s) := by
    rw [h4, div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * s * (4 / n) := mul_le_mul (by nlinarith) h5 (by nlinarith [norm_nonneg z])
          (by positivity)
      _ = 8 / (n * s) * s ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  nlinarith [norm_nonneg (mobInv (1 - s) z)]

/-- The pointwise comparison on one piece. -/
private theorem pointwise (hs0 : 0 < s) (hs1 : s ≤ 1) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hΛ : ‖Λ‖ ≤ 2) (hτ : ‖Λ - lam‖ ≤ τ)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = f ((1 - s : ℝ) : ℂ) +
      Λ * ((koebe z - koebe ((1 - s : ℝ) : ℂ)) * Complex.exp (g (mobInv (1 - s) z))))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h1 : s < ‖1 - z‖) (h2 : ‖1 - z‖ ≤ 2 * s) :
    ‖deriv f z - lam * deriv koebe z‖ ≤
      ‖(1 - ((1 - s : ℝ) : ℂ) ^ 2) / (1 - ((1 - s : ℝ) : ℂ) * z) ^ 2‖ ^ 2 *
        (162 * τ / s + 324 / s * (‖Complex.exp (g (mobInv (1 - s) z)) - 1‖ +
          ‖deriv g (mobInv (1 - s) z) * Complex.exp (g (mobInv (1 - s) z))‖)) := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have r0 : 0 ≤ 1 - s := by linarith
  have r1 : 1 - s < 1 := by linarith
  set ζ := mobInv (1 - s) z with hζ
  set J : ℂ := (1 - ((1 - s : ℝ) : ℂ) ^ 2) / (1 - ((1 - s : ℝ) : ℂ) * z) ^ 2 with hJ
  have hd := den_bounds hs0 hs1 hz1 h2
  have hdpos : 0 < ‖1 - ((1 - s : ℝ) : ℂ) * z‖ := hs0.trans_le hd.1
  -- the derivative of the automorphism is at least `1/(9s)`
  have hJ1 : 1 ≤ 9 * s * ‖J‖ := by
    have a1 : ‖(1 : ℂ) - ((1 - s : ℝ) : ℂ) ^ 2‖ = s * (2 - s) := by
      rw [show (1 : ℂ) - ((1 - s : ℝ) : ℂ) ^ 2 = ((s * (2 - s) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs0.le (by linarith))]
    rw [hJ, norm_div, norm_pow, a1, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    calc _ ≤ (3 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd.2 2
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hs0.le hs0.le) r0]
  have hJ2 : 1 ≤ 81 * s ^ 2 * ‖J‖ ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (9 * s * ‖J‖) ^ 2 := pow_le_pow_left₀ zero_le_one hJ1 2
      _ = _ := by ring
  have hJ3 : ‖J‖ ≤ 9 * s * ‖J‖ ^ 2 := by nlinarith [norm_nonneg J]
  -- the Koebe function
  have hk1 : ‖deriv koebe z‖ ≤ 2 / s ^ 3 := by
    rw [(hasDerivAt_koebe hz).deriv, norm_div, norm_pow]
    have a1 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    gcongr
  have hk2 : ‖koebe z - koebe ((1 - s : ℝ) : ℂ)‖ ≤ 2 / s ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖koebe z‖ ≤ 1 / s ^ 2 := by
      rw [koebe, norm_div, norm_pow]
      gcongr
    have a2 : ‖koebe ((1 - s : ℝ) : ℂ)‖ ≤ 1 / s ^ 2 := by
      rw [koebe, show (1 : ℂ) - ((1 - s : ℝ) : ℂ) = s by push_cast; ring, norm_div, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg r0]
      gcongr
    calc _ ≤ 1 / s ^ 2 + 1 / s ^ 2 := add_le_add a1 a2
      _ = _ := by ring
  -- the derivative of `f`
  have hder : deriv f z = Λ * (deriv koebe z * Complex.exp (g ζ) +
      (koebe z - koebe ((1 - s : ℝ) : ℂ)) * (Complex.exp (g ζ) * (deriv g ζ * J))) := by
    have hev : f =ᶠ[𝓝 z] fun w => f ((1 - s : ℝ) : ℂ) +
        Λ * ((koebe w - koebe ((1 - s : ℝ) : ℂ)) * Complex.exp (g (mobInv (1 - s) w))) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hrep w hw
    rw [hev.deriv_eq]
    have b1 := (hasDerivAt_koebe hz).sub_const (koebe ((1 - s : ℝ) : ℂ))
    have b2 := ((hg.differentiableAt (isOpen_ball.mem_nhds (mobInv_mem r0 r1 hz))).hasDerivAt.comp z
      (hasDerivAt_mobInv r0 r1 hz)).cexp
    have b3 := ((b1.mul b2).const_mul Λ).const_add (f ((1 - s : ℝ) : ℂ))
    have b4 := b3.deriv
    simp only [Function.comp_def, Pi.mul_def] at b4
    rw [b4, (hasDerivAt_koebe hz).deriv]
  set A := ‖Complex.exp (g ζ) - 1‖ with hA
  set B := ‖deriv g ζ * Complex.exp (g ζ)‖ with hB
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hsplit : deriv f z - lam * deriv koebe z = (Λ - lam) * deriv koebe z +
      Λ * (deriv koebe z * (Complex.exp (g ζ) - 1) +
        (koebe z - koebe ((1 - s : ℝ) : ℂ)) * ((deriv g ζ * Complex.exp (g ζ)) * J)) := by
    rw [hder]; ring
  have c1 : ‖deriv f z - lam * deriv koebe z‖ ≤
      τ * (2 / s ^ 3) + 2 * (2 / s ^ 3 * A + 2 / s ^ 2 * (B * ‖J‖)) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hτ hk1 (norm_nonneg _) hτ0
    · rw [norm_mul]
      refine mul_le_mul hΛ ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by norm_num)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hk1 hA0
      · rw [norm_mul, norm_mul (deriv g ζ * _)]
        exact mul_le_mul_of_nonneg_right hk2 (by positivity)
  refine c1.trans ?_
  have d1 : 2 / s ^ 3 ≤ 162 / s * ‖J‖ ^ 2 := by
    calc _ = 2 / s ^ 3 * 1 := by ring
      _ ≤ 2 / s ^ 3 * (81 * s ^ 2 * ‖J‖ ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have d2 : 2 / s ^ 2 * (B * ‖J‖) ≤ 18 / s * ‖J‖ ^ 2 * B := by
    calc _ ≤ 2 / s ^ 2 * (B * (9 * s * ‖J‖ ^ 2)) := by gcongr
      _ = _ := by field_simp; ring
  have d3 : τ * (2 / s ^ 3) ≤ τ * (162 / s * ‖J‖ ^ 2) := by gcongr
  have d4 : 2 / s ^ 3 * A ≤ 162 / s * ‖J‖ ^ 2 * A := by gcongr
  have d5 : 0 ≤ 1 / s * ‖J‖ ^ 2 * B := by positivity
  calc _ ≤ τ * (162 / s * ‖J‖ ^ 2) + 2 * (162 / s * ‖J‖ ^ 2 * A + 18 / s * ‖J‖ ^ 2 * B) := by
        linarith
    _ = ‖J‖ ^ 2 * (162 * τ / s + 324 / s * (A + B)) - 288 * (1 / s * ‖J‖ ^ 2 * B) := by ring
    _ ≤ _ := by linarith

/-- The integral over one piece. -/
theorem lintegral_piece_le (hs0 : 0 < s) (hs1 : s ≤ 1) (hn : 4 ≤ n)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ E) (hC : E ≤ C₀)
    (hΛ : ‖Λ‖ ≤ 2) (hτ : ‖Λ - lam‖ ≤ τ)
    (hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = f ((1 - s : ℝ) : ℂ) +
      Λ * ((koebe z - koebe ((1 - s : ℝ) : ℂ)) * Complex.exp (g (mobInv (1 - s) z)))) :
    ∫⁻ z in piece n s, ‖deriv f z - lam * deriv koebe z‖ₑ ≤ ENNReal.ofReal
      (162 * τ / s * (2 * Real.pi * (8 / (n * s))) + 324 / s *
        (4 * Real.pi * Real.exp C₀ * Real.sqrt E * Real.sqrt (8 / (n * s)))) := by
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hE0 : 0 ≤ E := by simpa using hE 0
  have hx0 : 0 < 1 / (n : ℝ) := by positivity
  have hb : piece n s ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball_zero_iff]; linarith [hz.1.2]
  set u := max 0 (1 - 8 / (n * s)) with hu
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u ≤ 1 := max_le zero_le_one (by linarith [show 0 < 8 / ((n : ℝ) * s) by positivity])
  have huv : 1 - u ≤ 8 / (n * s) := by linarith [le_max_right 0 (1 - 8 / ((n : ℝ) * s))]
  let Q : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (162 * τ / s) + ENNReal.ofReal (324 / s) *
    (‖Complex.exp (g ζ) - 1‖ₑ + ‖deriv g ζ * Complex.exp (g ζ)‖ₑ)
  have hr0 : 0 ≤ 1 - s := by linarith
  have hr1 : 1 - s < 1 := by linarith
  calc _ ≤ ∫⁻ z in piece n s, ENNReal.ofReal (‖(1 - ((1 - s : ℝ) : ℂ) ^ 2) /
        (1 - ((1 - s : ℝ) : ℂ) * z) ^ 2‖ ^ 2) * Q (mobInv (1 - s) z) := by
        refine setLIntegral_mono' (measurableSet_piece n s) fun z hz => ?_
        have h := pointwise hs0 hs1 hg hΛ hτ hrep (hb hz) hz.2.1 hz.2.2
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
        simp only [Q]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 324 / s) (by positivity),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ ∫⁻ z in annulus u, Q z := lintegral_mobInv_le hr0 hr1 (measurableSet_piece n s) hb
        (fun z hz => image_annulus hs0 hs1 hn hz) Q
    _ = ENNReal.ofReal (162 * τ / s) * volume (annulus u) + ENNReal.ofReal (324 / s) *
        ∫⁻ z in annulus u, (‖Complex.exp (g z) - 1‖ₑ + ‖deriv g z * Complex.exp (g z)‖ₑ) := by
        simp only [Q]
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (162 * τ / s) * ENNReal.ofReal (2 * Real.pi * (1 - u)) +
        ENNReal.ofReal (324 / s) * ENNReal.ofReal
          (4 * Real.pi * Real.exp C₀ * Real.sqrt E * Real.sqrt (1 - u)) := by
        gcongr
        · exact area_annulus_le u
        · exact lintegral_exp_le hg h0 hE hC hu0 hu1
    _ = ENNReal.ofReal (162 * τ / s * (2 * Real.pi * (1 - u)) + 324 / s *
        (4 * Real.pi * Real.exp C₀ * Real.sqrt E * Real.sqrt (1 - u))) := by
        have : 0 ≤ 1 - u := by linarith
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr

end
end DurenTauberianCoefficients
