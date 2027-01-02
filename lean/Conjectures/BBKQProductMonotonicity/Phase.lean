import Conjectures.BBKQProductMonotonicity.Damping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modulus and argument of one factor

`sinh (r (σ + i θ)) = sinh (r σ) exp (ell σ θ r + i ∫₀^θ turn σ r)`, where `turn σ r τ` is the real
part of `r coth (r (σ + i τ))`. The differences `deficit` of `turn` to its value at `τ = 0` give the
bounds of Lemma 5.5 for the argument.
-/

namespace BBKQProductMonotonicity

open Real

/-- The real part of `r coth (r (σ + i τ))`. -/
noncomputable def turn (σ r τ : ℝ) : ℝ :=
  r * (sinh (r * σ) * cosh (r * σ)) / (sinh (r * σ) ^ 2 + sin (r * τ) ^ 2)

/-- The difference of `turn` to its value at `τ = 0`. -/
noncomputable def deficit (σ r τ : ℝ) : ℝ := r * cosh (r * σ) / sinh (r * σ) - turn σ r τ

theorem turn_denom_pos {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (τ : ℝ) :
    0 < sinh (r * σ) ^ 2 + sin (r * τ) ^ 2 :=
  add_pos_of_pos_of_nonneg (pow_pos (sinh_pos_iff.2 (mul_pos hr hσ)) 2) (sq_nonneg _)

theorem continuous_turn {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) : Continuous (turn σ r) := by
  refine continuous_const.div (by fun_prop) fun τ => (turn_denom_pos hσ hr τ).ne'

theorem hasDerivAt_ell_theta {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (θ : ℝ) :
    HasDerivAt (fun θ => ell σ θ r)
      (r * (sin (r * θ) * cos (r * θ)) / (sinh (r * σ) ^ 2 + sin (r * θ) ^ 2)) θ := by
  have hS : 0 < sinh (r * σ) := sinh_pos_iff.2 (mul_pos hr hσ)
  have h2 : HasDerivAt (fun θ => sin (r * θ) ^ 2) (2 * sin (r * θ) * (cos (r * θ) * r)) θ :=
    ((hasDerivAt_const_mul r).sin.pow 2).congr_deriv (by simp)
  have h3 := (((h2.div_const (sinh (r * σ) ^ 2)).const_add 1).log
    (by have : 0 ≤ sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 := by positivity
        linarith)).const_mul (1 / 2)
  refine h3.congr_deriv ?_
  have h4 := turn_denom_pos hσ hr θ
  field_simp

/-- **The factor in polar form.** -/
theorem sinh_eq_polar {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (θ : ℝ) :
    Complex.sinh (r * (σ + θ * Complex.I)) = (sinh (r * σ) * exp (ell σ θ r) : ℝ) *
      Complex.exp ((∫ τ in (0 : ℝ)..θ, turn σ r τ : ℝ) * Complex.I) := by
  set α : ℝ → ℝ := fun θ => ∫ τ in (0 : ℝ)..θ, turn σ r τ with hα
  have hαd : ∀ θ, HasDerivAt α (turn σ r θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right ((continuous_turn hσ hr).intervalIntegrable _ _)
      ((continuous_turn hσ hr).stronglyMeasurableAtFilter _ _) (continuous_turn hσ hr).continuousAt
  have hgd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Complex.sinh (r * (σ + θ * Complex.I)) *
      Complex.exp (-(ell σ θ r + α θ * Complex.I))) 0 θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => (r : ℂ) * (σ + θ * Complex.I)) (r * (1 * Complex.I)) θ :=
      (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add (σ : ℂ)).const_mul _
    have hE : HasDerivAt (fun θ : ℝ => Complex.exp (-(ell σ θ r + α θ * Complex.I)))
        (Complex.exp (-(ell σ θ r + α θ * Complex.I)) *
          -((r * (sin (r * θ) * cos (r * θ)) / (sinh (r * σ) ^ 2 + sin (r * θ) ^ 2) : ℝ) +
            turn σ r θ * Complex.I)) θ :=
      (((hasDerivAt_ell_theta hσ hr θ).ofReal_comp).add
        (((hαd θ).ofReal_comp).mul_const Complex.I)).neg.cexp
    refine (((Complex.hasDerivAt_sinh _).comp θ h1).mul hE).congr_deriv ?_
    simp only [Function.comp_apply]
    have hD := (turn_denom_pos hσ hr θ).ne'
    have hD' : (sinh (r * σ) ^ 2 + sin (r * θ) ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hD
    have e1 : (r : ℂ) * (σ + θ * Complex.I) = (r * σ : ℝ) + (r * θ : ℝ) * Complex.I := by
      push_cast; ring
    have e2 : Complex.sinh ((r * σ : ℝ) + (r * θ : ℝ) * Complex.I) =
        sinh (r * σ) * cos (r * θ) + cosh (r * σ) * sin (r * θ) * Complex.I := by
      rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast; ring
    have e3 : Complex.cosh ((r * σ : ℝ) + (r * θ : ℝ) * Complex.I) =
        cosh (r * σ) * cos (r * θ) + sinh (r * σ) * sin (r * θ) * Complex.I := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast; ring
    have h3 : (cosh (r * σ) : ℂ) ^ 2 = sinh (r * σ) ^ 2 + 1 := by exact_mod_cast cosh_sq (r * σ)
    have h4 : (sin (r * θ) : ℂ) ^ 2 + cos (r * θ) ^ 2 = 1 := by
      exact_mod_cast sin_sq_add_cos_sq (r * θ)
    rw [e1, e2, e3, turn]
    generalize Complex.exp _ = W
    push_cast at hD' h3 h4 ⊢
    field_simp
    generalize Complex.sinh (↑r * ↑σ) = a at *
    generalize Complex.cosh (↑r * ↑σ) = b at *
    generalize Complex.sin (↑r * ↑θ) = s at *
    generalize Complex.cos (↑r * ↑θ) = c at *
    linear_combination (W * r * (a * s * (a ^ 2 + s ^ 2 - b ^ 2))) * Complex.I_sq +
      (W * r * a * s) * (h3 - h4)
  have hconst := is_const_of_deriv_eq_zero (fun θ => (hgd θ).differentiableAt)
    (fun θ => (hgd θ).deriv) θ 0
  have h0 : ell σ 0 r = 0 := by simp [ell]
  have h1 : α 0 = 0 := by simp [hα]
  rw [h0, h1] at hconst
  simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
  have h2 : Complex.exp (ell σ θ r + α θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_iff h2] at hconst
  rw [hconst, Complex.exp_add]
  push_cast
  ring

theorem norm_sinh {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (θ : ℝ) :
    ‖Complex.sinh (r * (σ + θ * Complex.I))‖ = sinh (r * σ) * exp (ell σ θ r) := by
  rw [sinh_eq_polar hσ hr, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg]
  exact mul_nonneg (sinh_nonneg_iff.2 (by positivity)) (exp_pos _).le

/-! ### Bounds for `deficit` -/

theorem deficit_eq {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (τ : ℝ) :
    deficit σ r τ = r * cosh (r * σ) / sinh (r * σ) * (sin (r * τ) ^ 2 /
      (sinh (r * σ) ^ 2 + sin (r * τ) ^ 2)) := by
  have hS : 0 < sinh (r * σ) := sinh_pos_iff.2 (mul_pos hr hσ)
  have h4 := turn_denom_pos hσ hr τ
  rw [deficit, turn]
  field_simp
  ring

theorem deficit_nonneg {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (τ : ℝ) : 0 ≤ deficit σ r τ := by
  have hS : 0 < sinh (r * σ) := sinh_pos_iff.2 (mul_pos hr hσ)
  have h4 := turn_denom_pos hσ hr τ
  have := cosh_pos (r * σ)
  rw [deficit_eq hσ hr]
  positivity

/-- The function `g₃ / 2` of the written proof. -/
noncomputable def gthree (v : ℝ) : ℝ := v ^ 3 * cosh v / sinh v ^ 3

/-- Lemma 5.5 (i) for the derivative of one factor. -/
theorem deficit_le {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (τ : ℝ) :
    deficit σ r τ ≤ τ ^ 2 / σ ^ 3 * gthree (r * σ) := by
  have hS : 0 < sinh (r * σ) := sinh_pos_iff.2 (mul_pos hr hσ)
  have h1 : sin (r * τ) ^ 2 / (sinh (r * σ) ^ 2 + sin (r * τ) ^ 2) ≤
      (r * τ) ^ 2 / sinh (r * σ) ^ 2 :=
    div_le_div₀ (sq_nonneg _) (sin_sq_le_sq) (by positivity)
      (le_add_of_nonneg_right (sq_nonneg _))
  have := cosh_pos (r * σ)
  rw [deficit_eq hσ hr, gthree]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem gthree_le_one {v : ℝ} (hv : 0 < v) : gthree v ≤ 1 := by
  have hS := sinh_pos_iff.2 hv
  have h1 := mul_cosh_le hv.le
  have h2 := le_sinh_sq hv.le
  rw [gthree, div_le_one (pow_pos hS 3)]
  calc v ^ 3 * cosh v = v ^ 2 * (v * cosh v) := by ring
    _ ≤ v ^ 2 * ((1 + v ^ 2 / 3) * sinh v) := mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
    _ = v ^ 2 * (1 + v ^ 2 / 3) * sinh v := by ring
    _ ≤ sinh v ^ 2 * sinh v := mul_le_mul_of_nonneg_right h2 hS.le
    _ = _ := by ring

/-- `σ` times `deficit` as a function of `v = r σ` and `y = r τ` is close to `y² / (v² + y²)`. -/
theorem deficit_close {v y : ℝ} (hv : 0 < v) (hv' : v ≤ 2.05) (hy : 0 ≤ y) (hy' : y ≤ 0.58) :
    0 ≤ y ^ 2 / (v ^ 2 + y ^ 2) -
        v * cosh v / sinh v * (sin y ^ 2 / (sinh v ^ 2 + sin y ^ 2)) ∧
      y ^ 2 / (v ^ 2 + y ^ 2) -
        v * cosh v / sinh v * (sin y ^ 2 / (sinh v ^ 2 + sin y ^ 2)) ≤ 0.13 * (v ^ 2 * y ^ 2) := by
  have hSh := sinh_pos_iff.2 hv
  have hC1 : v * cosh v / sinh v ≤ 1 + v ^ 2 / 3 := (div_le_iff₀ hSh).2 (mul_cosh_le hv.le)
  have hC2 : 1 + v ^ 2 / 3 - v ^ 4 / 45 ≤ v * cosh v / sinh v :=
    (le_div_iff₀ hSh).2 (le_mul_cosh hv.le)
  have hC3 := one_le_mul_coth hv
  have hS1 := le_sinh_sq hv.le
  have hS2 := sinh_sq_le hv.le (by linarith)
  have hs1 := sin_sq_ge y
  have hs2 := sin_sq_le' y
  have hs3 : 0 ≤ sin y ^ 2 := sq_nonneg _
  have hp0 : 0 < v ^ 2 := by positivity
  have hp1 : v ^ 2 ≤ 4.21 := by nlinarith
  have hr0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hr1 : y ^ 2 ≤ 0.34 := by nlinarith
  have hSp : 0 < sinh v ^ 2 := by positivity
  rw [show v ^ 4 = (v ^ 2) ^ 2 by ring] at hC2 hS2
  rw [show y ^ 4 = (y ^ 2) ^ 2 by ring] at hs1 hs2
  rw [show y ^ 6 = (y ^ 2) ^ 3 by ring] at hs2
  generalize v * cosh v / sinh v = C at *
  generalize sinh v ^ 2 = S at *
  generalize sin y ^ 2 = s at *
  generalize v ^ 2 = p at *
  generalize y ^ 2 = r at *
  have hD : 0 < (p + r) * (S + s) := by positivity
  have e : r / (p + r) - C * (s / (S + s)) = (r * S + s * (r - C * (p + r))) / ((p + r) * (S + s)) := by
    have : p + r ≠ 0 := by positivity
    have : S + s ≠ 0 := by positivity
    field_simp
    ring
  have hneg : r - C * (p + r) ≤ 0 := by nlinarith
  rw [e, div_le_iff₀ hD]
  constructor
  · refine div_nonneg ?_ hD.le
    have h1 : (r - r ^ 2 / 3 + 2 * r ^ 3 / 45) * (r - C * (p + r)) ≤ s * (r - C * (p + r)) :=
      mul_le_mul_of_nonpos_right hs2 hneg
    have h2 : 0 ≤ r - r ^ 2 / 3 + 2 * r ^ 3 / 45 := hs3.trans hs2
    have h3 : (r - r ^ 2 / 3 + 2 * r ^ 3 / 45) * (r - (1 + p / 3) * (p + r)) ≤
        (r - r ^ 2 / 3 + 2 * r ^ 3 / 45) * (r - C * (p + r)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h2
    have h4 : r * (p * (1 + p / 3)) ≤ r * S := mul_le_mul_of_nonneg_left hS1 hr0
    have h5 : 0 ≤ r * p * ((r / 3 - 2 * r ^ 2 / 45) * ((p + r) / 3) - 2 * r ^ 2 / 45) := by
      refine mul_nonneg (by positivity) ?_
      have : r / 3 - 2 * r ^ 2 / 45 = r * (1 / 3 - 2 * r / 45) := by ring
      rw [this]
      have h6 : 0.3 ≤ 1 / 3 - 2 * r / 45 := by linarith
      nlinarith [mul_nonneg hr0 hp0.le, mul_nonneg hr0 hr0]
    nlinarith
  · have h1 : s * (r - C * (p + r)) ≤ (r - r ^ 2 / 3) * (r - C * (p + r)) :=
      mul_le_mul_of_nonpos_right hs1 hneg
    have h2 : 0 ≤ r - r ^ 2 / 3 := by nlinarith
    have h3 : (r - r ^ 2 / 3) * (r - C * (p + r)) ≤
        (r - r ^ 2 / 3) * (r - (1 + p / 3 - p ^ 2 / 45) * (p + r)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h2
    have h4 : 0.13 * (p * r) * ((p + r) * (S + (r - r ^ 2 / 3))) ≤
        0.13 * (p * r) * ((p + r) * (S + s)) := by gcongr
    have h5 : r * S ≤ r * (p * (1 + p / 3 + 4 * p ^ 2 / 45)) := mul_le_mul_of_nonneg_left hS2 hr0
    have h6 : 0.13 * (p * r) * ((p + r) * (p * (1 + p / 3) + (r - r ^ 2 / 3))) ≤
        0.13 * (p * r) * ((p + r) * (S + (r - r ^ 2 / 3))) := by gcongr
    have h7 : 0 ≤ p * r * (0.13 * (p + r) * (p * (1 + p / 3) + (r - r ^ 2 / 3)) -
        (4 / 45 * p ^ 2 + (p + r) * p / 45 + r / 3 * (p + r) * (1 / 3 - p / 45))) := by
      refine mul_nonneg (by positivity) ?_
      have a1 : 0 ≤ r ^ 2 * (0.34 - r) := mul_nonneg (sq_nonneg r) (by linarith)
      have a2 : 0 ≤ p * r * (0.34 - r) := mul_nonneg (by positivity) (by linarith)
      have a3 : 0 ≤ p ^ 2 * r := by positivity
      have a4 : 0 ≤ p ^ 3 := by positivity
      have a5 : 0 ≤ p * r := by positivity
      have a6 : 0 ≤ p ^ 2 := by positivity
      have a7 : 0 ≤ r ^ 2 := by positivity
      have a8 : 0 ≤ p * r ^ 2 := by positivity
      linarith
    have h8 : r * (p * (1 + p / 3 + 4 * p ^ 2 / 45)) +
        (r - r ^ 2 / 3) * (r - (1 + p / 3 - p ^ 2 / 45) * (p + r)) ≤
        0.13 * (p * r) * ((p + r) * (p * (1 + p / 3) + (r - r ^ 2 / 3))) := by
      rw [← sub_nonneg]
      convert h7 using 1
      ring
    linarith

/-- Lemma 5.5 (ii) for the derivative of one pair of factors. -/
theorem abs_deficit_sub_le {σ z w τ : ℝ} (hσ : 0 < σ) (hz : 0 < z) (hzw : z ≤ w) (hτ : 0 ≤ τ)
    (hw : w * σ ≤ 2.05) (hw' : w * τ ≤ 0.58) :
    |deficit σ z τ - deficit σ w τ| ≤ 0.13 * σ * τ ^ 2 * w ^ 4 := by
  have hw0 := hz.trans_le hzw
  have key : ∀ r, 0 < r → r ≤ w → 0 ≤ τ ^ 2 / (σ ^ 2 + τ ^ 2) - σ * deficit σ r τ ∧
      τ ^ 2 / (σ ^ 2 + τ ^ 2) - σ * deficit σ r τ ≤ 0.13 * (σ ^ 2 * τ ^ 2) * w ^ 4 := by
    intro r hr hrw
    have h1 := deficit_close (v := r * σ) (y := r * τ) (by positivity)
      ((mul_le_mul_of_nonneg_right hrw hσ.le).trans hw) (by positivity)
      ((mul_le_mul_of_nonneg_right hrw hτ).trans hw')
    have e1 : (r * τ) ^ 2 / ((r * σ) ^ 2 + (r * τ) ^ 2) = τ ^ 2 / (σ ^ 2 + τ ^ 2) := by
      have : σ ^ 2 + τ ^ 2 ≠ 0 := by positivity
      rw [show (r * σ) ^ 2 + (r * τ) ^ 2 = r ^ 2 * (σ ^ 2 + τ ^ 2) by ring, mul_pow]
      exact mul_div_mul_left _ _ (by positivity)
    have e2 : r * σ * cosh (r * σ) / sinh (r * σ) * (sin (r * τ) ^ 2 /
        (sinh (r * σ) ^ 2 + sin (r * τ) ^ 2)) = σ * deficit σ r τ := by
      rw [deficit_eq hσ hr]; ring
    rw [e1, e2] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    have : r ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ hr.le hrw 4
    calc _ = 0.13 * (σ ^ 2 * τ ^ 2) * r ^ 4 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨h1, h2⟩ := key z hz hzw
  obtain ⟨h3, h4⟩ := key w hw0 le_rfl
  have h5 : |σ * (deficit σ z τ - deficit σ w τ)| ≤ σ * (0.13 * σ * τ ^ 2 * w ^ 4) := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hσ] at h5
  exact le_of_mul_le_mul_left h5 hσ

end BBKQProductMonotonicity
