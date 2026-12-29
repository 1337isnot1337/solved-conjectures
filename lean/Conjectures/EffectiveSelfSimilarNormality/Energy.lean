import Conjectures.EffectiveSelfSimilarNormality.Interval
import Conjectures.PisotRajchmanNormality.Reduction
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Energy of the Fourier transform on frequency intervals

If intervals have mass at most `C |I| ^ σ`, the quadratic mean of the Fourier transform and of its
derivative over an interval of length `R` at any place is at most `C' R ^ (1 - σ)`.
-/

open MeasureTheory Filter Topology Set
open PisotRajchmanNormality
open scoped ComplexConjugate ENNReal

namespace EffectiveSelfSimilarNormality

/-- The Gaussian weight. -/
noncomputable def gw (R c t : ℝ) : ℝ := Real.exp (-(Real.pi / R ^ 2) * (t - c) ^ 2)

lemma integrable_gw {R : ℝ} (hR : 0 < R) (c : ℝ) : Integrable (gw R c) :=
  (integrable_exp_neg_mul_sq (b := Real.pi / R ^ 2) (by positivity)).comp_sub_right c

lemma norm_integral_gw {R : ℝ} (hR : 0 < R) (c s : ℝ) :
    ‖∫ t : ℝ, (gw R c t : ℂ) * ex (t * s)‖ = R * Real.exp (-(Real.pi * (R * s) ^ 2)) := by
  have e1 : ∫ t : ℝ, (gw R c t : ℂ) * ex (t * s)
      = ex (c * s) * ∫ x : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) * x)
          * Complex.exp (-((Real.pi / R ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    rw [← integral_const_mul, ← integral_add_right_eq_self _ c]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gw, add_sub_cancel_right]
    rw [add_mul, ex_add, ex_eq (x * s)]
    push_cast
    rw [show Complex.I * (2 * Real.pi * s) * x = 2 * Real.pi * (x * s) * Complex.I by ring]
    ring
  have hb : 0 < (((Real.pi / R ^ 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  rw [e1, fourierIntegral_gaussian hb, norm_mul, norm_ex, one_mul, norm_mul]
  congr 1
  · rw [show (Real.pi : ℂ) / ((Real.pi / R ^ 2 : ℝ) : ℂ) = ((R ^ 2 : ℝ) : ℂ) by
      push_cast; field_simp, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hR.le]
  · rw [show -((2 * Real.pi * s : ℝ) : ℂ) ^ 2 / (4 * ((Real.pi / R ^ 2 : ℝ) : ℂ))
      = ((-(Real.pi * (R * s) ^ 2) : ℝ) : ℂ) by push_cast; field_simp; ring, Complex.norm_exp_ofReal]

section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The transform of a density. -/
noncomputable def ftg (μ : Measure ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u, g u * ex (t * u) ∂μ

lemma continuous_ftg {g : ℝ → ℂ} (hg : Measurable g) {G : ℝ} (hG : ∀ᵐ u ∂μ, ‖g u‖ ≤ G) :
    Continuous (ftg μ g) := by
  unfold ftg
  refine continuous_of_dominated (bound := fun _ => G)
    (fun t => (hg.mul (continuous_ex.comp (by fun_prop)).measurable).aestronglyMeasurable)
    (fun t => ?_) (integrable_const _)
    (ae_of_all _ fun u => continuous_const.mul (continuous_ex.comp (by fun_prop)))
  filter_upwards [hG] with u hu
  rw [norm_mul, norm_ex, mul_one]; exact hu

/-- The Gaussian mean square of a transform. -/
lemma integral_gw_mul_sq_le {g : ℝ → ℂ} (hg : Measurable g) {G : ℝ}
    (hG : ∀ᵐ u ∂μ, ‖g u‖ ≤ G) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    ∫ t, gw R c t * ‖ftg μ g t‖ ^ 2 ≤ G ^ 2 * R *
      ∫ x, ∫ y, Real.exp (-(Real.pi * (R * (x - y)) ^ 2)) ∂μ ∂μ := by
  have hG' : ∀ᵐ z ∂(μ.prod μ), ‖g z.1‖ ≤ G ∧ ‖g z.2‖ ≤ G :=
    (Measure.quasiMeasurePreserving_fst.ae hG).and (Measure.quasiMeasurePreserving_snd.ae hG)
  let k : ℝ × ℝ → ℂ := fun z => g z.1 * conj (g z.2)
  have hkm : Measurable k := (hg.comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp (hg.comp measurable_snd))
  have hkb : ∀ᵐ z ∂(μ.prod μ), ‖k z‖ ≤ G ^ 2 := by
    filter_upwards [hG'] with z hz
    simp only [k, norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul hz.1 hz.2 (norm_nonneg _) ((norm_nonneg _).trans hz.1)
  have e1 : ∀ t, ((‖ftg μ g t‖ ^ 2 : ℝ) : ℂ) = ∫ z, k z * ex (t * (z.1 - z.2)) ∂(μ.prod μ) := by
    intro t
    have : ∀ z : ℝ × ℝ, k z * ex (t * (z.1 - z.2))
        = (g z.1 * ex (t * z.1)) * conj (g z.2 * ex (t * z.2)) := by
      intro z
      simp only [k, map_mul]
      rw [← ex_neg, mul_sub, sub_eq_add_neg, ex_add]; ring
    simp only [this]
    rw [integral_prod_mul (fun x => g x * ex (t * x)) (fun y => conj (g y * ex (t * y))),
      integral_conj]
    unfold ftg
    rw [Complex.mul_conj']; push_cast; rfl
  have hexm : Measurable fun q : ℝ × (ℝ × ℝ) => ex (q.1 * (q.2.1 - q.2.2)) :=
    (continuous_ex.comp (by fun_prop)).measurable
  have hint : Integrable (Function.uncurry fun (t : ℝ) (z : ℝ × ℝ) =>
      (gw R c t : ℂ) * (k z * ex (t * (z.1 - z.2)))) (volume.prod (μ.prod μ)) := by
    have h1 : Integrable (fun q : ℝ × (ℝ × ℝ) => (gw R c q.1 : ℂ) * k q.2)
        (volume.prod (μ.prod μ)) :=
      (integrable_gw hR c).ofReal.mul_prod
        (Integrable.of_bound hkm.aestronglyMeasurable _ hkb)
    refine (h1.mul_bdd (c := 1) hexm.aestronglyMeasurable
      (ae_of_all _ fun q => (norm_ex _).le)).congr (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry]; ring
  have e2 : ((∫ t, gw R c t * ‖ftg μ g t‖ ^ 2 : ℝ) : ℂ)
      = ∫ z, k z * (∫ t : ℝ, (gw R c t : ℂ) * ex (t * (z.1 - z.2))) ∂(μ.prod μ) := by
    rw [← integral_complex_ofReal]
    calc _ = ∫ t : ℝ, ∫ z, (gw R c t : ℂ) * (k z * ex (t * (z.1 - z.2))) ∂(μ.prod μ) := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only
          rw [integral_const_mul, ← e1]; push_cast; rfl
      _ = _ := by
          rw [integral_integral_swap hint]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  have h3 : Measurable fun z : ℝ × ℝ => Real.exp (-(Real.pi * (R * (z.1 - z.2)) ^ 2)) := by fun_prop
  have h4 : Integrable (fun z : ℝ × ℝ => Real.exp (-(Real.pi * (R * (z.1 - z.2)) ^ 2)))
      (μ.prod μ) := Integrable.of_bound h3.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.2 (by positivity))
  have h5 := le_abs_self (∫ t, gw R c t * ‖ftg μ g t‖ ^ 2)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e2] at h5
  refine h5.trans ?_
  rw [← integral_prod _ h4, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h4.const_mul _) ?_
  filter_upwards [hkb] with z hz
  rw [norm_mul, norm_integral_gw hR]
  calc _ ≤ G ^ 2 * (R * Real.exp (-(Real.pi * (R * (z.1 - z.2)) ^ 2))) := by gcongr
    _ = _ := by ring

/-- The Gaussian correlation of a measure with small intervals. -/
lemma exists_gauss_corr {σ : ℝ} (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∫ x, ∫ y, Real.exp (-(Real.pi * (R * (x - y)) ^ 2)) ∂μ ∂μ ≤ C * R ^ (-σ) := by
  obtain ⟨C₀, hC₀⟩ := hμ
  set C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ x y : ℝ, x ≤ y → μ.real (Icc x y) ≤ C * (y - x) ^ σ := fun x y hxy =>
    (hC₀ x y hxy).trans (by
      gcongr
      exact le_max_left _ _)
  let a : ℕ → ℝ := fun n => Real.exp 1 * Real.exp (-n)
  let w : ℕ → ℝ := fun n => a n * (C * (2 * (n + 1)))
  have hw : Summable w := by
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 0 one_pos
    refine ((h1.add h2).mul_left (Real.exp 1 * C * 2)).congr fun n => ?_
    simp only [w, a, pow_one, pow_zero, neg_mul, one_mul]; ring
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  refine ⟨∑' n, w n, tsum_nonneg hw0, fun R hR => ?_⟩
  have hinner : ∀ x, ∫ y, Real.exp (-(Real.pi * (R * (x - y)) ^ 2)) ∂μ
      ≤ (∑' n, w n) * R ^ (-σ) := by
    intro x
    let B : ℕ → Set ℝ := fun n => Icc (x - (n + 1) / R) (x + (n + 1) / R)
    have hpt : ∀ y, ENNReal.ofReal (Real.exp (-(Real.pi * (R * (x - y)) ^ 2)))
        ≤ ∑' n, (B n).indicator (fun _ => ENNReal.ofReal (a n)) y := by
      intro y
      set z := |R * (x - y)| with hz
      have hz0 : 0 ≤ z := abs_nonneg _
      set n := ⌊z⌋₊
      have h1 : z < n + 1 := Nat.lt_floor_add_one z
      have h2 : (n : ℝ) ≤ z := Nat.floor_le hz0
      refine le_trans ?_ (ENNReal.le_tsum n)
      have hy : y ∈ B n := by
        have h3 : |x - y| ≤ (n + 1) / R := by
          rw [le_div_iff₀ hR]
          rw [hz, abs_mul, abs_of_pos hR] at h1
          linarith
        obtain ⟨h4, h5⟩ := abs_le.1 h3
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hy]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [a]
      rw [← Real.exp_add, Real.exp_le_exp, ← sq_abs (R * (x - y)), ← hz]
      nlinarith [Real.pi_gt_three, sq_nonneg (z - 1)]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
      (by fun_prop : Measurable fun y => Real.exp (-(Real.pi * (R * (x - y)) ^ 2))).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_tsum fun n => (measurable_const.indicator measurableSet_Icc).aemeasurable,
      ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hw.mul_right _)]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_indicator_const measurableSet_Icc, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (ha0 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [w]
    rw [mul_assoc (a n)]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 n)
    refine (hC _ _ (by have : 0 ≤ ((n : ℝ) + 1) / R := by positivity
                       linarith)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [show x + ((n : ℝ) + 1) / R - (x - (n + 1) / R) = (2 * (n + 1)) * R⁻¹ by
      rw [div_eq_mul_inv]; ring, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h6 : (1 : ℝ) ≤ 2 * (n + 1) := by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                          linarith
    calc _ ≤ (2 * ((n : ℝ) + 1)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h6 hσ1
      _ = _ := Real.rpow_one _
  calc _ ≤ ∫ _x, (∑' n, w n) * R ^ (-σ) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun y => (Real.exp_pos _).le)
          (integrable_const _) (ae_of_all _ hinner)
    _ = _ := by simp

/-- The quadratic mean of a transform over an interval of length `R`. -/
lemma exists_energy {σ : ℝ} (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {g : ℝ → ℂ}
    (hg : Measurable g) {G : ℝ} (hG : ∀ᵐ u ∂μ, ‖g u‖ ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c R : ℝ, 0 < R →
      ∫ t in c..(c + R), ‖ftg μ g t‖ ^ 2 ≤ C * R ^ (1 - σ) := by
  obtain ⟨C, hC0, hC⟩ := exists_gauss_corr hσ1 hμ
  refine ⟨Real.exp 1 * (G ^ 2 * C), by positivity, fun c R hR => ?_⟩
  have hcont : Continuous fun t => ‖ftg μ g t‖ ^ 2 := (continuous_ftg hg hG).norm.pow 2
  have hbd : ∀ t, ‖ftg μ g t‖ ≤ G := fun t => by
    have : ∀ᵐ u ∂μ, ‖g u * ex (t * u)‖ ≤ G := by
      filter_upwards [hG] with u hu; rwa [norm_mul, norm_ex, mul_one]
    exact (norm_integral_le_of_norm_le_const this).trans (by simp)
  have hint : Integrable fun t => gw R (c + R / 2) t * ‖ftg μ g t‖ ^ 2 :=
    (integrable_gw hR _).mul_bdd (c := G ^ 2) hcont.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2)
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc _ ≤ ∫ t in Ioc c (c + R), Real.exp 1 * (gw R (c + R / 2) t * ‖ftg μ g t‖ ^ 2) := by
        refine setIntegral_mono_on (hcont.integrableOn_Ioc) (hint.const_mul _).integrableOn
          measurableSet_Ioc fun t ht => ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (by positivity) ?_
        unfold gw
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h1 : (t - (c + R / 2)) ^ 2 ≤ R ^ 2 / 4 := by
          have : |t - (c + R / 2)| ≤ R / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [← sq_abs]
          nlinarith [abs_nonneg (t - (c + R / 2))]
        have h2 : Real.pi / R ^ 2 * (t - (c + R / 2)) ^ 2 ≤ Real.pi / R ^ 2 * (R ^ 2 / 4) := by
          gcongr
        have h3 : Real.pi / R ^ 2 * (R ^ 2 / 4) = Real.pi / 4 := by field_simp
        linarith [Real.pi_lt_four]
    _ ≤ ∫ t, Real.exp 1 * (gw R (c + R / 2) t * ‖ftg μ g t‖ ^ 2) :=
        setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun t => by
          simp only [Pi.zero_apply, gw]; positivity)
    _ ≤ Real.exp 1 * (G ^ 2 * R * (C * R ^ (-σ))) := by
        rw [integral_const_mul]
        gcongr
        exact (integral_gw_mul_sq_le hg hG hR _).trans (by gcongr; exact hC R hR)
    _ = _ := by
        rw [show (1 : ℝ) - σ = 1 + -σ by ring, Real.rpow_add hR, Real.rpow_one]; ring

end

end EffectiveSelfSimilarNormality
