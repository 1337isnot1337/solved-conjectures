import Conjectures.BBKQProductMonotonicity.Fourier
import Conjectures.BBKQProductMonotonicity.Saddle
import Conjectures.BBKQProductMonotonicity.OuterCombine
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The contour

Near the real axis the line of integration is moved to the saddle point `σ`. On each line the
integrand is written in polar form.
-/

namespace BBKQProductMonotonicity

open Real Finset

theorem sinh_line_ne_zero {σ : ℝ} (hσ : 0 < σ) (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    Complex.sinh (r * (σ + θ * Complex.I)) ≠ 0 := by
  have h := norm_sinh hσ hr θ
  have h1 : 0 < sinh (r * σ) * exp (ell σ θ r) :=
    mul_pos (sinh_pos_iff.2 (mul_pos hr hσ)) (exp_pos _)
  rw [← h] at h1
  exact norm_pos_iff.1 h1

/-- The phase of the integrand on the line `σ`. -/
noncomputable def psi (A B : ℕ) (σ θ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..θ, ∑ i ∈ range A, (deficit σ (zz i) τ - deficit σ (zz i + B) τ)

theorem continuous_deficit {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) : Continuous (deficit σ r) :=
  continuous_const.sub (continuous_turn hσ hr)

theorem psi_eq {A B : ℕ} {σ t : ℝ} (hσ : 0 < σ) (ht : dphi A B σ = t) (θ : ℝ) :
    ∑ i ∈ range A, ((∫ τ in (0 : ℝ)..θ, turn σ (zz i + B) τ) - ∫ τ in (0 : ℝ)..θ, turn σ (zz i) τ) -
      t * θ = psi A B σ θ := by
  have hc := fun (r : ℝ) (hr : 0 < r) => (continuous_turn hσ hr).intervalIntegrable
    (μ := MeasureTheory.volume) 0 θ
  have hd : ∀ i, Continuous fun τ => deficit σ (zz i) τ - deficit σ (zz i + B) τ := fun i =>
    (continuous_deficit hσ (zz_pos i)).sub (continuous_deficit hσ (zzB_pos B i))
  have h1 : ∀ i ∈ range A, (∫ τ in (0 : ℝ)..θ, turn σ (zz i + B) τ) -
      (∫ τ in (0 : ℝ)..θ, turn σ (zz i) τ) =
      (∫ τ in (0 : ℝ)..θ, (deficit σ (zz i) τ - deficit σ (zz i + B) τ)) +
        ((zz i + B) * cosh ((zz i + B) * σ) / sinh ((zz i + B) * σ) -
          zz i * cosh (zz i * σ) / sinh (zz i * σ)) * θ := fun i _ => by
    rw [← intervalIntegral.integral_sub (hc _ (zzB_pos B i)) (hc _ (zz_pos i))]
    have e : ((zz i + B) * cosh ((zz i + B) * σ) / sinh ((zz i + B) * σ) -
        zz i * cosh (zz i * σ) / sinh (zz i * σ)) * θ = ∫ _ in (0 : ℝ)..θ,
        ((zz i + B) * cosh ((zz i + B) * σ) / sinh ((zz i + B) * σ) -
          zz i * cosh (zz i * σ) / sinh (zz i * σ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [e, ← intervalIntegral.integral_add ((hd i).intervalIntegrable _ _) (by simp)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [deficit]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul, ← dphi, ht, add_sub_cancel_right, psi,
    intervalIntegral.integral_finsetSum fun i _ => (hd i).intervalIntegrable _ _]

theorem F_polar (A B : ℕ) {σ t : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    F A B t (σ + θ * Complex.I) = (Er A B σ * exp (-(t * σ)) * exp (-gain A B σ θ) : ℝ) *
      Complex.exp ((∑ i ∈ range A, ((∫ τ in (0 : ℝ)..θ, turn σ (zz i + B) τ) -
        ∫ τ in (0 : ℝ)..θ, turn σ (zz i) τ) - t * θ : ℝ) * Complex.I) := by
  have h1 : ∀ i ∈ range A, Complex.sinh ((zz i + B : ℝ) * (σ + θ * Complex.I)) /
      Complex.sinh ((zz i : ℝ) * (σ + θ * Complex.I)) =
      ((sinh ((zz i + B) * σ) / sinh (zz i * σ) : ℝ) : ℂ) *
      ((exp (-(ell σ θ (zz i) - ell σ θ (zz i + B))) : ℝ) : ℂ) *
      Complex.exp (((∫ τ in (0 : ℝ)..θ, turn σ (zz i + B) τ) -
        ∫ τ in (0 : ℝ)..θ, turn σ (zz i) τ : ℝ) * Complex.I) := fun i _ => by
    have hz := zz_pos i
    have hS : ((sinh (zz i * σ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sinh_pos_iff.2 (mul_pos hz hσ)).ne'
    rw [sinh_eq_polar hσ (zzB_pos B i), sinh_eq_polar hσ hz]
    have e1 : exp (-(ell σ θ (zz i) - ell σ θ (zz i + B))) =
        exp (ell σ θ (zz i + B)) / exp (ell σ θ (zz i)) := by rw [← exp_sub]; congr 1; ring
    rw [e1, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    push_cast
    have h2 := Complex.exp_ne_zero (ell σ θ (zz i))
    have h3 := Complex.exp_ne_zero ((∫ τ in (0 : ℝ)..θ, turn σ (zz i) τ : ℝ) * Complex.I)
    push_cast at hS
    field_simp
  have h4 : Complex.exp (-(t * (σ + θ * Complex.I))) =
      ((exp (-(t * σ)) : ℝ) : ℂ) * Complex.exp ((-(t * θ) : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [F, prod_congr rfl h1, prod_mul_distrib, prod_mul_distrib, h4, ← Complex.ofReal_prod,
    ← Complex.ofReal_prod, ← exp_sum, ← Complex.exp_sum, sum_neg_distrib, ← gain, ← Er,
    sub_eq_add_neg (∑ i ∈ range A, _), Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_sum, sum_mul]
  push_cast
  ring

theorem norm_F (A B : ℕ) {σ t : ℝ} (hσ : 0 < σ) (θ : ℝ) : ‖F A B t (σ + θ * Complex.I)‖ =
    Er A B σ * exp (-(t * σ)) * exp (-gain A B σ θ) := by
  rw [F_polar A B hσ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg]
  have := Er_pos A B hσ
  positivity

theorem re_F {A B : ℕ} {σ t : ℝ} (hσ : 0 < σ) (ht : dphi A B σ = t) (θ : ℝ) :
    (F A B t (σ + θ * Complex.I)).re =
      Er A B σ * exp (-(t * σ)) * (exp (-gain A B σ θ) * cos (psi A B σ θ)) := by
  rw [F_polar A B hσ, psi_eq hσ ht, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- **The change of the contour.** -/
theorem contour (A B : ℕ) {t σ s c : ℝ} (hσ : 0 < σ) (hσs : σ ≤ s) (hc' : c ≤ π) :
    (∫ θ in (0 : ℝ)..c, (F A B t (σ + θ * Complex.I)).re) -
        (∫ x in σ..s, ‖F A B t (x + c * Complex.I)‖) - (∫ θ in c..π, ‖F A B t (s + θ * Complex.I)‖) ≤
      ∫ θ in (0 : ℝ)..π, (F A B t (s + θ * Complex.I)).re := by
  have hs := hσ.trans_le hσs
  have hcσ := continuous_F A B t (sinh_line_ne_zero hσ)
  have hcs := continuous_F A B t (sinh_line_ne_zero hs)
  have hdiff : ∀ u : ℂ, 0 < u.re → DifferentiableAt ℂ (F A B t) u := by
    intro u hu
    unfold F
    refine DifferentiableAt.mul (DifferentiableAt.fun_finsetProd fun i _ => ?_) (by fun_prop)
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) ?_
    have := sinh_line_ne_zero hu (zz i) (zz_pos i) u.im
    rwa [Complex.re_add_im] at this
  have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (F A B t) σ (s + c * Complex.I)
    (fun u hu => (hdiff u (by
      have := (Complex.mem_reProdIm.1 hu).1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.uIcc_of_le hσs] at this
      exact hσ.trans_le this.1)).differentiableWithinAt)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at h1
  have h2 := congrArg Complex.im h1
  have hreal : (∫ x in σ..s, F A B t x).im = 0 := by
    have : ∀ x : ℝ, F A B t x = ((F A B t x).re : ℂ) := fun x => by
      have h := F_conj A B t (x : ℂ)
      rw [Complex.conj_ofReal] at h
      exact (Complex.conj_eq_iff_re.1 h.symm).symm
    rw [intervalIntegral.integral_congr fun x _ => this x, intervalIntegral.integral_ofReal,
      Complex.ofReal_im]
  have hre : ∀ {v : ℝ}, 0 < v → (Continuous fun θ : ℝ => F A B t (v + θ * Complex.I)) →
      (∫ θ in (0 : ℝ)..c, F A B t (v + θ * Complex.I)).re =
        ∫ θ in (0 : ℝ)..c, (F A B t (v + θ * Complex.I)).re := fun {v} _ hcont => by
    have := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
    simpa using this.symm
  simp only [Complex.add_im, Complex.sub_im, hreal, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_add, hre hσ hcσ, hre hs hcs, Complex.zero_im] at h2
  have h3 : |(∫ x in σ..s, F A B t (x + c * Complex.I)).im| ≤
      ∫ x in σ..s, ‖F A B t (x + c * Complex.I)‖ :=
    (Complex.abs_im_le_norm _).trans (intervalIntegral.norm_integral_le_integral_norm hσs)
  have h4 : -(∫ θ in c..π, ‖F A B t (s + θ * Complex.I)‖) ≤
      ∫ θ in c..π, (F A B t (s + θ * Complex.I)).re := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hc' (hcs.norm.neg.intervalIntegrable _ _)
      ((Complex.continuous_re.comp hcs).intervalIntegrable _ _) fun θ _ => ?_
    exact neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have h5 : Continuous fun θ : ℝ => (F A B t (s + θ * Complex.I)).re :=
    Complex.continuous_re.comp hcs
  rw [← intervalIntegral.integral_add_adjacent_intervals (h5.intervalIntegrable 0 c)
    (h5.intervalIntegrable c π)]
  have := abs_le.1 h3
  linarith

end BBKQProductMonotonicity
