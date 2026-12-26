import Definitions.Def_Prove2MeBetaPrimeConvolution
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic


/-!
# The self-convolution of the beta-prime law

This module proves Conjecture 1 of Ferreira and Simon, *Convolution of beta prime distribution*
(arXiv:2108.09244): for every `a > 0` and `0 < b < 1/2`, the sum of two independent beta-prime
variables with parameters `a, b` has the law of `X * (1 + √(U / V))` with independent factors,
where `X` is beta-prime with parameters `2 a, b`, `U` is beta with parameters `a, 1/2`, and `V` is
beta with parameters `b, 1/2 - b`. The main theorem is `self_convolution`.

The proof compares the moments of order `-t`, `0 < t < 2 a`, of the two sides. It differs from the
written proof: no hypergeometric function occurs. The moments are integrals over the real line in
logarithmic coordinates, with values in `ℝ≥0∞`. They are compared with the gamma integral, the
Gaussian integral, Tonelli's theorem, one-variable substitutions and the duplication formula.

* `euler_symm` takes the place of Euler's and Pfaff's transformations. It is used once for the sum
  (`sum_first`) and once for the inner integral that this produces (`sum_second`).
* `quadratic` takes the place of the quadratic transformation DLMF 15.8.15. It rests on
  `macdonald`, a Laplace transform for the Macdonald integral, which follows from the Gaussian
  mixture `exp_mixture`.
* `neg_powers_ext` recovers a positive law from its finite moments of order `-t` on an interval
  `0 < t < r`, by analytic continuation of the generating function.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal NNReal

namespace FerreiraSimonBetaPrime

/-! ## Tools for nonnegative integrals over the real line -/

private lemma lint_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ} (hc : 0 ≤ c)
    (f : X → ℝ) :
    ∫⁻ x, ENNReal.ofReal (c * f x) ∂μ = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma lint_mul' {X : Type*} [MeasurableSpace X] {μ : Measure X} (c : ℝ)
    (f : X → ℝ≥0∞) : ∫⁻ x, ENNReal.ofReal c * f x ∂μ = ENNReal.ofReal c * ∫⁻ x, f x ∂μ :=
  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Reversal of the order in a threefold integral. -/
private lemma swap3 {F : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z = ∫⁻ z, ∫⁻ y, ∫⁻ x, F x y z := by
  have h1 (x : ℝ) : ∫⁻ y, ∫⁻ z, F x y z = ∫⁻ z, ∫⁻ y, F x y z :=
    lintegral_lintegral_swap
      (hF.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (x, q.1, q.2))).aemeasurable
  have h2 (z : ℝ) : ∫⁻ x, ∫⁻ y, F x y z = ∫⁻ y, ∫⁻ x, F x y z :=
    lintegral_lintegral_swap
      (hF.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, q.2, z))).aemeasurable
  simp_rw [h1, ← h2]
  apply lintegral_lintegral_swap
  exact (Measurable.lintegral_prod_right' (f := fun r : (ℝ × ℝ) × ℝ => F r.1.1 r.2 r.1.2)
    (hF.comp (by fun_prop : Measurable fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2, r.1.2)))).aemeasurable

/-- The substitution `x = exp s`. -/
private lemma lint_exp (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, f x = ∫⁻ s, ENNReal.ofReal (exp s) * f (exp s) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := exp) (f' := exp) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn f
  rw [image_univ, range_exp] at h
  simpa [abs_of_pos (exp_pos _)] using h

/-- The gamma integral in logarithmic coordinates. -/
private lemma gamma_log {p k : ℝ} (hp : 0 < p) (hk : 0 < k) :
    ∫⁻ s, ENNReal.ofReal (exp (p * s - k * exp s)) = ENNReal.ofReal (Gamma p * k ^ (-p)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi hp hk
  have hpos : 0 < (1 / k) ^ p * Gamma p := mul_pos (by positivity) (Gamma_pos_of_pos hp)
  have h' := ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (h.trans_ne hpos.ne'))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => by
      show 0 ≤ _; positivity)
  rw [h, lint_exp] at h'
  rw [show Gamma p * k ^ (-p) = (1 / k) ^ p * Gamma p by
    rw [one_div, inv_rpow hk.le, rpow_neg hk.le, mul_comm], h']
  refine lintegral_congr fun s => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, rpow_def_of_pos (exp_pos s), log_exp, ← exp_add,
    ← exp_add]
  congr 2; ring

private lemma one_add_exp_pos (x : ℝ) : 0 < 1 + exp x := by positivity

private lemma exp_rpow (x y : ℝ) : (exp x) ^ y = exp (x * y) := (exp_mul x y).symm

/-- The beta integral in logarithmic coordinates. -/
private lemma beta_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ s, ENNReal.ofReal (exp (p * s) * (1 + exp s) ^ (-(p + q))) =
      ENNReal.ofReal (Gamma p * Gamma q / Gamma (p + q)) := by
  have hG := Gamma_pos_of_pos (add_pos hp hq)
  have hGp := Gamma_pos_of_pos hp
  have h : ENNReal.ofReal (Gamma (p + q)) *
      ∫⁻ s, ENNReal.ofReal (exp (p * s) * (1 + exp s) ^ (-(p + q))) =
      ENNReal.ofReal (Gamma p * Gamma q) := by
    rw [← lint_mul hG.le]
    calc _ = ∫⁻ s, ∫⁻ g, ENNReal.ofReal (exp (p * s + (p + q) * g - exp g - exp g * exp s)) := by
          refine lintegral_congr fun s => ?_
          rw [show Gamma (p + q) * (exp (p * s) * (1 + exp s) ^ (-(p + q))) =
            exp (p * s) * (Gamma (p + q) * (1 + exp s) ^ (-(p + q))) by ring,
            ENNReal.ofReal_mul (exp_pos _).le, ← gamma_log (add_pos hp hq) (one_add_exp_pos s),
            ← lint_mul (exp_pos _).le]
          refine lintegral_congr fun g => ?_
          rw [← exp_add]; congr 2; ring
      _ = ∫⁻ g, ∫⁻ s, ENNReal.ofReal (exp (p * s + (p + q) * g - exp g - exp g * exp s)) :=
          lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)
      _ = ∫⁻ g, ENNReal.ofReal (Gamma p * exp (q * g - 1 * exp g)) := by
          refine lintegral_congr fun g => ?_
          rw [show Gamma p * exp (q * g - 1 * exp g) =
            exp ((p + q) * g - exp g) * (Gamma p * (exp g) ^ (-p)) by
              rw [exp_rpow, mul_left_comm, ← exp_add]; congr 2; ring,
            ENNReal.ofReal_mul (exp_pos _).le, ← gamma_log hp (exp_pos g),
            ← lint_mul (exp_pos _).le]
          refine lintegral_congr fun s => ?_
          rw [← exp_add ((p + q) * g - exp g)]; congr 2; ring
      _ = _ := by
          rw [lint_mul hGp.le, gamma_log hq one_pos, ← ENNReal.ofReal_mul hGp.le, one_rpow, mul_one]
  rw [mul_comm] at h
  rw [ENNReal.ofReal_div_of_pos hG]
  exact ENNReal.eq_div_iff (by simpa using hG) ENNReal.ofReal_ne_top |>.2
    (by rw [mul_comm]; exact h)

/-- Two Euler integrals of the same function: the symmetry of `₂F₁` in its numerator parameters. -/
private lemma euler_symm {p q c k : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : p + q = 2 * c)
    (hk : 0 < k) :
    ENNReal.ofReal (Gamma c * Gamma c) *
      ∫⁻ x, ENNReal.ofReal (exp (p * x) * (1 + exp x) ^ (-c) * (1 + k * exp x) ^ (-c)) =
    ENNReal.ofReal (Gamma p * Gamma q) *
      ∫⁻ w, ENNReal.ofReal (exp (c * w) * (1 + k * exp w) ^ (-p) * (1 + exp w) ^ (-q)) := by
  have hc0 : 0 < c := by linarith
  have hGc := Gamma_pos_of_pos hc0
  have hGp := Gamma_pos_of_pos hp
  have hGq := Gamma_pos_of_pos hq
  have hk' (x : ℝ) : 0 < 1 + k * exp x := by positivity
  let F := fun x g w : ℝ => ENNReal.ofReal
    (exp (p * x + 2 * c * g + c * w - exp g * (1 + exp w) - exp g * (1 + k * exp w) * exp x))
  calc _ = ∫⁻ x, ∫⁻ g, ∫⁻ w, F x g w := by
        rw [← lint_mul (by positivity)]
        refine lintegral_congr fun x => ?_
        rw [show Gamma c * Gamma c * (exp (p * x) * (1 + exp x) ^ (-c) * (1 + k * exp x) ^ (-c)) =
          (exp (p * x) * (Gamma c * (1 + k * exp x) ^ (-c))) *
            (Gamma c * (1 + exp x) ^ (-c)) by ring,
          ENNReal.ofReal_mul (by have := hk' x; positivity), ← gamma_log hc0 (one_add_exp_pos x),
          ← lint_mul' ]
        refine lintegral_congr fun g => ?_
        rw [mul_comm (exp (p * x)), ENNReal.ofReal_mul (by have := hk' x; positivity),
          ← gamma_log hc0 (hk' x), mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_right_eq_self _ g]
        refine lintegral_congr fun w => ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, exp_add w g]
        unfold F; congr 2; ring
    _ = ∫⁻ w, ∫⁻ g, ∫⁻ x, F x g w := swap3 (by unfold F; fun_prop)
    _ = _ := by
        rw [← lint_mul (by positivity)]
        refine lintegral_congr fun w => ?_
        have hw := hk' w
        have h1 (g : ℝ) : ∫⁻ x, F x g w = ENNReal.ofReal
            (exp (c * w) * (Gamma p * (1 + k * exp w) ^ (-p)) *
              exp (q * g - (1 + exp w) * exp g)) := by
          rw [show exp (c * w) * (Gamma p * (1 + k * exp w) ^ (-p)) *
              exp (q * g - (1 + exp w) * exp g) =
            exp (2 * c * g + c * w - exp g * (1 + exp w)) *
              (Gamma p * (exp g * (1 + k * exp w)) ^ (-p)) by
              rw [mul_rpow (exp_pos _).le hw.le, exp_rpow,
                show 2 * c * g + c * w - exp g * (1 + exp w) =
                  c * w + (q * g - (1 + exp w) * exp g) + p * g by rw [← hc]; ring,
                exp_add _ (p * g), exp_add (c * w), show g * -p = -(p * g) by ring, exp_neg]
              field_simp,
            ENNReal.ofReal_mul (exp_pos _).le, ← gamma_log hp (by positivity),
            ← lint_mul (exp_pos _).le]
          refine lintegral_congr fun x => ?_
          rw [← exp_add]; unfold F; congr 2; ring
        simp_rw [h1]
        rw [lint_mul (by positivity), gamma_log hq (one_add_exp_pos w),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The Macdonald integral of order one half, before normalization. -/
private lemma cosh_half {z : ℝ} (hz : 0 < z) :
    ∫⁻ s, ENNReal.ofReal (exp (s / 2 - z * cosh s)) = ENNReal.ofReal (√(2 * π / z) * exp (-z)) := by
  set I := ∫⁻ s, ENNReal.ofReal (exp (s / 2 - z * cosh s)) with hI
  let r := √(2 * z)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = 2 * z := sq_sqrt (by positivity)
  have hneg : I = ∫⁻ s, ENNReal.ofReal (exp (-s / 2 - z * cosh s)) := by
    rw [hI, ← lintegral_neg_eq_self]
    simp_rw [cosh_neg]
  have hg : ENNReal.ofReal √π = ∫⁻ x, ENNReal.ofReal (exp (-x ^ 2)) := by
    have h := integral_gaussian 1
    have hi := integrable_exp_neg_mul_sq one_pos
    have h' := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)
    rw [h, div_one] at h'
    simpa only [neg_mul, one_mul] using h'
  have hsub : ENNReal.ofReal √π =
      ∫⁻ s, ENNReal.ofReal (r / 2 * cosh (s / 2) * exp (-(2 * z * sinh (s / 2) ^ 2))) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun s => r * sinh (s / 2))
      (f' := fun s => r / 2 * cosh (s / 2)) MeasurableSet.univ
      (fun x _ => by
        have := (((hasDerivAt_id x).div_const 2).sinh).const_mul r
        exact (this.congr_deriv (by simp; ring)).hasDerivWithinAt)
      (fun x _ y _ h => by
        have := sinh_injective (mul_left_cancel₀ hr.ne' h)
        linarith) (fun x => ENNReal.ofReal (exp (-x ^ 2)))
    rw [image_univ, (show Function.Surjective fun s => r * sinh (s / 2) from fun x => by
      obtain ⟨y, hy⟩ := sinh_surjective (x / r)
      exact ⟨2 * y, by
        simp only []; rw [mul_div_cancel_left₀ _ two_ne_zero, hy]; field_simp⟩).range_eq,
      setLIntegral_univ, setLIntegral_univ, ← hg] at h
    rw [h]
    refine lintegral_congr fun s => ?_
    have := cosh_pos (s / 2)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), mul_pow, hr2]
  have h2 : ENNReal.ofReal 2 * I = ENNReal.ofReal 2 * ENNReal.ofReal (√(2 * π / z) * exp (-z)) := by
    calc _ = I + I := by rw [ENNReal.ofReal_ofNat, two_mul]
      _ = ∫⁻ s, ENNReal.ofReal ((4 / r * exp (-z)) *
            (r / 2 * cosh (s / 2) * exp (-(2 * z * sinh (s / 2) ^ 2)))) := by
          nth_rw 2 [hneg]
          rw [hI, ← lintegral_add_left (by fun_prop)]
          refine lintegral_congr fun s => ?_
          rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
          congr 1
          have : cosh s = 1 + 2 * sinh (s / 2) ^ 2 := by
            have h1 := cosh_two_mul (s / 2)
            have h2 := cosh_sq (s / 2)
            rw [mul_div_cancel₀ _ two_ne_zero] at h1
            linarith
          rw [this, show s / 2 - z * (1 + 2 * sinh (s / 2) ^ 2) =
            s / 2 + (-z + -(2 * z * sinh (s / 2) ^ 2)) by ring,
            show -s / 2 - z * (1 + 2 * sinh (s / 2) ^ 2) =
            -(s / 2) + (-z + -(2 * z * sinh (s / 2) ^ 2)) by ring, exp_add, exp_add (-(s / 2)),
            exp_add (-z), cosh_eq (s / 2)]
          field_simp; ring
      _ = _ := by
          rw [lint_mul (by positivity), ← hsub, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : √(2 * π / z) = 2 * √π / r := by
            unfold r
            rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
              mul_self_sqrt (by positivity), mul_mul_mul_comm, mul_self_sqrt pi_pos.le]
            field_simp
          rw [this]; ring
  exact (ENNReal.mul_right_inj (by simp) ENNReal.ofReal_ne_top).1 h2

/-- An exponential as a mixture of Gaussians. -/
private lemma exp_mixture {y l : ℝ} (hy : 0 < y) (hl : 0 < l) :
    ∫⁻ s, ENNReal.ofReal (exp (s / 2 - y ^ 2 * exp s - l ^ 2 / 4 * exp (-s))) =
      ENNReal.ofReal (√π * (y⁻¹ * exp (-(l * y)))) := by
  rw [← lintegral_add_right_eq_self _ (log (l / (2 * y)))]
  have h (s : ℝ) : exp ((s + log (l / (2 * y))) / 2 - y ^ 2 * exp (s + log (l / (2 * y))) -
      l ^ 2 / 4 * exp (-(s + log (l / (2 * y))))) =
      √(l / (2 * y)) * exp (s / 2 - (l * y) * cosh s) := by
    have h0 : 0 < l / (2 * y) := by positivity
    rw [neg_add, exp_add s, exp_add (-s), exp_neg (log _), exp_log h0, sqrt_eq_rpow,
      rpow_def_of_pos h0, ← exp_add, cosh_eq]
    congr 1; field_simp; ring
  simp_rw [h]
  rw [lint_mul (by positivity), cosh_half (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc, ← sqrt_mul (by positivity), ← mul_assoc]
  congr 2
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), mul_mul_mul_comm,
    mul_self_sqrt pi_pos.le]
  field_simp


/-! ## The quadratic step -/

/-- The Macdonald integral of order `-b` as a Laplace transform. -/
private lemma macdonald {b : ℝ} (hb : b < 1 / 2) (h : ℝ) :
    ENNReal.ofReal (Gamma (1 / 2 - b)) * ∫⁻ s, ENNReal.ofReal (exp (-b * s - 2 * exp h * cosh s)) =
      ENNReal.ofReal (√π * exp (-(b * h))) * ∫⁻ x, ENNReal.ofReal (exp ((1 / 2 - b) * x) *
        ((√(1 + exp x))⁻¹ * exp (-(2 * exp h * √(1 + exp x))))) := by
  have hb' : 0 < 1 / 2 - b := by linarith
  have hG := Gamma_pos_of_pos hb'
  let F := fun x s : ℝ => ENNReal.ofReal
    (exp (-(b * h) + (1 / 2 - b) * x + s / 2 - (1 + exp x) * exp s - exp (2 * h) * exp (-s)))
  symm
  calc _ = ∫⁻ x, ∫⁻ s, F x s := by
        rw [← lint_mul (by positivity)]
        refine lintegral_congr fun x => ?_
        have hx := one_add_exp_pos x
        rw [show √π * exp (-(b * h)) * (exp ((1 / 2 - b) * x) *
            ((√(1 + exp x))⁻¹ * exp (-(2 * exp h * √(1 + exp x))))) =
            exp (-(b * h) + (1 / 2 - b) * x) *
              (√π * ((√(1 + exp x))⁻¹ * exp (-(2 * exp h * √(1 + exp x))))) by
            rw [exp_add]; ring,
          ENNReal.ofReal_mul (exp_pos _).le, ← exp_mixture (sqrt_pos.2 hx) (by positivity),
          ← lint_mul (exp_pos _).le]
        refine lintegral_congr fun s => ?_
        rw [← exp_add, sq_sqrt hx.le, mul_pow, ← exp_nat_mul]
        unfold F; congr 2; push_cast; ring
    _ = ∫⁻ s, ∫⁻ x, F x s := lintegral_lintegral_swap (by unfold F Function.uncurry; fun_prop)
    _ = ∫⁻ s, ENNReal.ofReal (Gamma (1 / 2 - b) *
          exp (b * (s - h) - 2 * exp h * cosh (s - h))) := by
        refine lintegral_congr fun s => ?_
        rw [show Gamma (1 / 2 - b) * exp (b * (s - h) - 2 * exp h * cosh (s - h)) =
          exp (-(b * h) + s / 2 - exp s - exp (2 * h) * exp (-s)) *
            (Gamma (1 / 2 - b) * exp s ^ (-(1 / 2 - b))) by
            rw [exp_rpow, mul_left_comm, ← exp_add, cosh_eq,
              show 2 * exp h * ((exp (s - h) + exp (-(s - h))) / 2) =
                exp h * exp (s - h) + exp h * exp (-(s - h)) by ring,
              ← exp_add, ← exp_add, ← exp_add]
            congr 2; ring_nf,
          ENNReal.ofReal_mul (exp_pos _).le, ← gamma_log hb' (exp_pos s), ← lint_mul (exp_pos _).le]
        refine lintegral_congr fun x => ?_
        rw [← exp_add (-(b * h) + s / 2 - exp s - exp (2 * h) * exp (-s))]
        unfold F; congr 2; ring
    _ = _ := by
        rw [lint_mul hG.le]
        simp_rw [sub_eq_add_neg _ h]
        rw [lintegral_add_right_eq_self
          (fun s => ENNReal.ofReal (exp (b * s - 2 * exp h * cosh s))) (-h),
          ← lintegral_neg_eq_self]
        simp_rw [cosh_neg, mul_neg, neg_mul]

/-- The quadratic step: it takes the place of DLMF 15.8.15 in the written proof. -/
private lemma quadratic {b t Y : ℝ} (hb0 : 0 < b) (hb : b < 1 / 2) (ht : 0 < t) (hY : 0 < Y) :
    ENNReal.ofReal (Gamma (1 / 2 - b) * Gamma (b + t)) *
      ∫⁻ s, ENNReal.ofReal (exp (-b * s) * (2 * cosh s + 2 * Y) ^ (-(b + t))) =
    ENNReal.ofReal (√π * Gamma t * 2 ^ (-t)) *
      ∫⁻ x, ENNReal.ofReal (exp ((1 / 2 - b) * x) *
        ((√(1 + exp x))⁻¹ * (√(1 + exp x) + Y) ^ (-t))) := by
  have hbt : 0 < b + t := by linarith
  have hG := Gamma_pos_of_pos (show 0 < 1 / 2 - b by linarith)
  have hGt := Gamma_pos_of_pos ht
  have hGb := Gamma_pos_of_pos hbt
  let A := fun s h : ℝ => ENNReal.ofReal
    (exp (-b * s + (b + t) * h - (2 * cosh s + 2 * Y) * exp h))
  let B := fun h x : ℝ => ENNReal.ofReal (√π * exp (t * h - 2 * Y * exp h) *
    (exp ((1 / 2 - b) * x) * ((√(1 + exp x))⁻¹ * exp (-(2 * exp h * √(1 + exp x))))))
  calc _ = ENNReal.ofReal (Gamma (1 / 2 - b)) * ∫⁻ s, ∫⁻ h, A s h := by
        rw [ENNReal.ofReal_mul hG.le, mul_assoc, ← lint_mul hGb.le]
        congr 1
        refine lintegral_congr fun s => ?_
        have := cosh_pos s
        rw [mul_left_comm, ENNReal.ofReal_mul (exp_pos _).le, ← gamma_log hbt (by positivity),
          ← lint_mul (exp_pos _).le]
        refine lintegral_congr fun h => ?_
        rw [← exp_add]; unfold A; congr 2; ring
    _ = ENNReal.ofReal (Gamma (1 / 2 - b)) * ∫⁻ h, ∫⁻ s, A s h := by
        rw [lintegral_lintegral_swap (by unfold A Function.uncurry; fun_prop)]
    _ = ∫⁻ h, ∫⁻ x, B h x := by
        rw [← lint_mul']
        refine lintegral_congr fun h => ?_
        have h1 : ∫⁻ s, A s h = ENNReal.ofReal (exp ((b + t) * h - 2 * Y * exp h)) *
            ∫⁻ s, ENNReal.ofReal (exp (-b * s - 2 * exp h * cosh s)) := by
          rw [← lint_mul (exp_pos _).le]
          refine lintegral_congr fun s => ?_
          rw [← exp_add]; unfold A; congr 2; ring
        rw [h1, mul_left_comm, macdonald hb, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
          mul_left_comm, ← exp_add, ← lint_mul (by positivity)]
        refine lintegral_congr fun x => ?_
        unfold B; congr 4; ring
    _ = ∫⁻ x, ∫⁻ h, B h x := lintegral_lintegral_swap (by unfold B Function.uncurry; fun_prop)
    _ = _ := by
        rw [← lint_mul (by positivity)]
        refine lintegral_congr fun x => ?_
        have hx := sqrt_pos.2 (one_add_exp_pos x)
        rw [show √π * Gamma t * 2 ^ (-t) * (exp ((1 / 2 - b) * x) *
            ((√(1 + exp x))⁻¹ * (√(1 + exp x) + Y) ^ (-t))) =
            (√π * (exp ((1 / 2 - b) * x) * (√(1 + exp x))⁻¹)) *
              (Gamma t * (2 * (√(1 + exp x) + Y)) ^ (-t)) by
            rw [mul_rpow two_pos.le (by positivity)]; ring,
          ENNReal.ofReal_mul (by positivity), ← gamma_log ht (by positivity),
          ← lint_mul (by positivity)]
        refine lintegral_congr fun h => ?_
        unfold B
        rw [show t * h - 2 * (√(1 + exp x) + Y) * exp h =
          (t * h - 2 * Y * exp h) + -(2 * exp h * √(1 + exp x)) by ring, exp_add]
        congr 1; ring

/-- The substitution `cosh (v / 2) = √(1 + exp x)`, used on both half-lines. -/
private lemma cosh_subst (F : ℝ → ℝ≥0∞) :
    ∫⁻ v, F (cosh (v / 2)) =
      2 * ∫⁻ x, ENNReal.ofReal (exp (x / 2) * (√(1 + exp x))⁻¹) * F (√(1 + exp x)) := by
  have hsq (x : ℝ) : 1 + exp (x / 2) ^ 2 = 1 + exp x := by
    rw [← exp_nat_mul]; congr 2; push_cast; ring
  have h1 : ∫⁻ v in Ioi 0, F (cosh (v / 2)) =
      ∫⁻ x, ENNReal.ofReal (exp (x / 2) * (√(1 + exp x))⁻¹) * F (√(1 + exp x)) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => 2 * arsinh (exp (x / 2)))
      (f' := fun x => exp (x / 2) * (√(1 + exp x))⁻¹) MeasurableSet.univ
      (fun x _ => by
        have := ((((hasDerivAt_id x).div_const 2).exp).arsinh).const_mul 2
        refine (this.congr_deriv ?_).hasDerivWithinAt
        simp only [id_eq, smul_eq_mul, hsq]; ring)
      (fun x _ y _ h => by
        have := exp_injective (arsinh_injective (mul_left_cancel₀ two_ne_zero h))
        linarith) (fun v => F (cosh (v / 2)))
    have hr : (fun x => 2 * arsinh (exp (x / 2))) '' univ = Ioi 0 := by
      ext v
      simp only [image_univ, mem_range, mem_Ioi]
      constructor
      · rintro ⟨x, rfl⟩
        have := arsinh_pos_iff.2 (exp_pos (x / 2)); positivity
      · intro hv
        have : 0 < sinh (v / 2) := sinh_pos_iff.2 (by linarith)
        refine ⟨2 * log (sinh (v / 2)), ?_⟩
        rw [mul_div_cancel_left₀ _ two_ne_zero, exp_log this, arsinh_sinh]; ring
    rw [hr, setLIntegral_univ] at h
    rw [h]
    refine lintegral_congr fun x => ?_
    rw [abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ two_ne_zero, cosh_arsinh, hsq]
  have h2 : ∫⁻ v in Iic 0, F (cosh (v / 2)) = ∫⁻ v in Ioi 0, F (cosh (v / 2)) := by
    rw [setLIntegral_congr Iio_ae_eq_Iic.symm, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_neg_eq_self]
    refine lintegral_congr fun v => ?_
    simp only [indicator, mem_Iio, mem_Ioi, Left.neg_neg_iff, neg_div, cosh_neg]
  rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi, h2, h1, two_mul]

/-- Factorization of the kernel of the sum in the symmetric coordinates. -/
private lemma kernel_factor (s v : ℝ) :
    (1 + exp (s + v / 2)) * (1 + exp (-v) * exp (s + v / 2)) =
      exp s * (2 * cosh s + 2 * cosh (v / 2)) := by
  rw [cosh_eq, cosh_eq, ← exp_add, show -v + (s + v / 2) = s - v / 2 by ring]
  have h1 : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have h2 : exp (s + v / 2) * exp (s - v / 2) = exp s * exp s := by
    rw [← exp_add, ← exp_add]; ring_nf
  have h3 : exp (s - v / 2) = exp s * exp (-(v / 2)) := by rw [← exp_add]; ring_nf
  linear_combination h2 - h1 + exp_add s (v / 2) + h3

/-! ## The transform of the sum -/

/-- The kernel of the sum, first symmetrization. -/
private lemma sum_first {a b t : ℝ} (hb0 : 0 < b) (ht : 0 < t) (hta : t < 2 * a) :
    ENNReal.ofReal (Gamma (a + b) * Gamma (a + b)) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (a * x) * (1 + exp x) ^ (-(a + b)) * (exp (a * y) * (1 + exp y) ^ (-(a + b))) *
        (exp x + exp y) ^ (-t)) =
    ENNReal.ofReal (Gamma (2 * a - t) * Gamma (2 * b + t)) * ∫⁻ v, ∫⁻ w, ENNReal.ofReal
      (exp ((a - t) * v) * (1 + exp v) ^ (-(2 * a - t)) *
        (exp ((b + t) * w) * (1 + exp (-v) * exp w) ^ (-t) * (1 + exp w) ^ (-(2 * b + t)))) := by
  let A := fun x v : ℝ => ENNReal.ofReal
    (exp (a * v) * (1 + exp v) ^ (-t) * (exp ((2 * a - t) * x) * (1 + exp x) ^ (-(a + b)) *
      (1 + exp v * exp x) ^ (-(a + b))))
  let B := fun v w : ℝ => ENNReal.ofReal
    (exp (a * v) * (1 + exp v) ^ (-t) * (exp ((a + b) * w) * (1 + exp v * exp w) ^ (-(2 * a - t)) *
      (1 + exp w) ^ (-(2 * b + t))))
  have hA : ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (a * x) * (1 + exp x) ^ (-(a + b)) * (exp (a * y) * (1 + exp y) ^ (-(a + b))) *
        (exp x + exp y) ^ (-t)) = ∫⁻ x, ∫⁻ v, A x v := by
    refine lintegral_congr fun x => ?_
    rw [← lintegral_add_right_eq_self _ x]
    refine lintegral_congr fun v => ?_
    unfold A
    rw [show exp x + exp (v + x) = exp x * (1 + exp v) by rw [exp_add]; ring,
      mul_rpow (exp_pos _).le (one_add_exp_pos v).le, exp_rpow, exp_add v x,
      show (2 * a - t) * x = a * x + a * x + x * -t by ring, exp_add _ (x * -t),
      exp_add (a * x), mul_add a v x, exp_add (a * v)]
    congr 1; ring
  rw [hA, lintegral_lintegral_swap (by unfold A Function.uncurry; fun_prop)]
  calc _ = ENNReal.ofReal (Gamma (2 * a - t) * Gamma (2 * b + t)) * ∫⁻ v, ∫⁻ w, B v w := by
        rw [← lint_mul', ← lint_mul']
        refine lintegral_congr fun v => ?_
        have hv := one_add_exp_pos v
        unfold A B
        rw [lint_mul (by positivity), lint_mul (by positivity), mul_left_comm,
          euler_symm (p := 2 * a - t) (q := 2 * b + t) (by linarith) (by linarith) (by ring)
            (exp_pos v), mul_left_comm]
    _ = _ := by
        congr 1
        rw [lintegral_lintegral_swap (by unfold B Function.uncurry; fun_prop)]
        have h (w : ℝ) : ∫⁻ v, B v w = ∫⁻ v, B (v - w) w := by
          simp_rw [sub_eq_add_neg]
          exact (lintegral_add_right_eq_self (fun v => B v w) (-w)).symm
        simp_rw [h]
        rw [lintegral_lintegral_swap (by unfold B Function.uncurry; fun_prop)]
        refine lintegral_congr fun v => lintegral_congr fun w => ?_
        unfold B
        rw [show exp (v - w) * exp w = exp v by rw [← exp_add, sub_add_cancel],
          show 1 + exp (v - w) = exp (v - w) * (1 + exp (-v) * exp w) by
            rw [mul_add, ← exp_add, ← exp_add, show v - w + (-v + w) = 0 by ring, exp_zero]; ring,
          mul_rpow (exp_pos _).le (by positivity), exp_rpow]
        congr 1
        rw [show exp (a * (v - w)) * (exp ((v - w) * -t) * (1 + exp (-v) * exp w) ^ (-t)) *
          (exp ((a + b) * w) * (1 + exp v) ^ (-(2 * a - t)) * (1 + exp w) ^ (-(2 * b + t))) =
          (exp (a * (v - w)) * exp ((v - w) * -t) * exp ((a + b) * w)) *
          ((1 + exp (-v) * exp w) ^ (-t) * (1 + exp v) ^ (-(2 * a - t)) *
            (1 + exp w) ^ (-(2 * b + t))) by ring,
          ← exp_add, ← exp_add, show a * (v - w) + (v - w) * -t + (a + b) * w =
            (a - t) * v + (b + t) * w by ring, exp_add]
        ring

/-- The kernel of the sum, second symmetrization. -/
private lemma sum_second {b t : ℝ} (hb0 : 0 < b) (ht : 0 < t) (v : ℝ) :
    ENNReal.ofReal (Gamma t * Gamma (2 * b + t)) * ∫⁻ w, ENNReal.ofReal
      (exp ((b + t) * w) * (1 + exp (-v) * exp w) ^ (-t) * (1 + exp w) ^ (-(2 * b + t))) =
    ENNReal.ofReal (Gamma (b + t) * Gamma (b + t)) * (ENNReal.ofReal (exp (t * v / 2)) *
      ∫⁻ s, ENNReal.ofReal (exp (-b * s) * (2 * cosh s + 2 * cosh (v / 2)) ^ (-(b + t)))) := by
  rw [← euler_symm ht (by linarith) (by ring) (exp_pos (-v)), ← lint_mul (exp_pos _).le,
    ← lintegral_add_right_eq_self _ (v / 2)]
  congr 1
  refine lintegral_congr fun s => ?_
  have h1 := cosh_pos s
  have h2 := cosh_pos (v / 2)
  rw [mul_assoc (exp _), ← mul_rpow (by positivity) (by positivity), kernel_factor,
    mul_rpow (by positivity) (by positivity), exp_rpow, ← mul_assoc, ← mul_assoc,
    ← exp_add, ← exp_add]
  congr 3; ring

/-- The kernel of the sum equals, up to a constant, the kernel of the product. -/
private lemma sum_kernel {a b t : ℝ} (hb0 : 0 < b) (hb : b < 1 / 2) (ht : 0 < t)
    (hta : t < 2 * a) :
    ENNReal.ofReal (Gamma (a + b) * Gamma (a + b) * Gamma t * Gamma (1 / 2 - b)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (a * x) * (1 + exp x) ^ (-(a + b)) * (exp (a * y) * (1 + exp y) ^ (-(a + b))) *
        (exp x + exp y) ^ (-t)) =
    ENNReal.ofReal (Gamma (2 * a - t) * Gamma (b + t) * √π * Gamma t * 2 ^ (1 - 2 * a)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (1 / 2 * x) * (1 + exp x) ^ (-(a + 1 / 2)) *
        (exp ((1 / 2 - b) * y) * (1 + exp y) ^ (-(b + (1 / 2 - b)))) *
        (1 + √(1 + exp y) / √(1 + exp x)) ^ (-t)) := by
  have hG1 := Gamma_pos_of_pos (show 0 < a + b by linarith)
  have hG2 := Gamma_pos_of_pos (show 0 < 1 / 2 - b by linarith)
  have hG3 := Gamma_pos_of_pos ht
  have hG4 := Gamma_pos_of_pos (show 0 < 2 * a - t by linarith)
  have hG5 := Gamma_pos_of_pos (show 0 < b + t by linarith)
  have hG6 := Gamma_pos_of_pos (show 0 < 2 * b + t by linarith)
  let F : ℝ → ℝ≥0∞ := fun Y => ENNReal.ofReal ((2 * Y) ^ (-(2 * a - t))) *
    ∫⁻ x, ENNReal.ofReal (exp ((1 / 2 - b) * x) *
      ((√(1 + exp x))⁻¹ * (√(1 + exp x) + Y) ^ (-t)))
  have hv (v : ℝ) : ENNReal.ofReal (Gamma t * Gamma (2 * b + t) * Gamma (1 / 2 - b)) *
      ∫⁻ w, ENNReal.ofReal (exp ((a - t) * v) * (1 + exp v) ^ (-(2 * a - t)) *
        (exp ((b + t) * w) * (1 + exp (-v) * exp w) ^ (-t) * (1 + exp w) ^ (-(2 * b + t)))) =
      ENNReal.ofReal (Gamma (b + t) * √π * Gamma t * 2 ^ (-t)) * F (cosh (v / 2)) := by
    have h1 := one_add_exp_pos v
    have hc := cosh_pos (v / 2)
    have hq := quadratic hb0 hb ht hc
    have hk : exp ((a - t) * v) * (1 + exp v) ^ (-(2 * a - t)) * exp (t * v / 2) =
        (2 * cosh (v / 2)) ^ (-(2 * a - t)) := by
      have : 1 + exp v = exp (v / 2) * (2 * cosh (v / 2)) := by
        rw [cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← exp_add, ← exp_add, add_halves,
          add_neg_cancel, exp_zero, add_comm]
      rw [this, mul_rpow (by positivity) (by positivity), exp_rpow, mul_right_comm, ← mul_assoc,
        ← exp_add, ← exp_add,
        show (a - t) * v + t * v / 2 + v / 2 * -(2 * a - t) = 0 by ring, exp_zero, one_mul]
    rw [lint_mul (by positivity), mul_comm _ (Gamma (1 / 2 - b)), ENNReal.ofReal_mul hG2.le,
      mul_assoc, mul_left_comm (ENNReal.ofReal (Gamma t * _)), sum_second hb0 ht,
      ENNReal.ofReal_mul hG5.le]
    calc _ = ENNReal.ofReal (exp ((a - t) * v) * (1 + exp v) ^ (-(2 * a - t)) * exp (t * v / 2)) *
          ENNReal.ofReal (Gamma (b + t)) * (ENNReal.ofReal (Gamma (1 / 2 - b) * Gamma (b + t)) *
          ∫⁻ s, ENNReal.ofReal (exp (-b * s) * (2 * cosh s + 2 * cosh (v / 2)) ^ (-(b + t)))) := by
          rw [ENNReal.ofReal_mul (q := exp (t * v / 2)) (by positivity),
            ENNReal.ofReal_mul (p := Gamma (1 / 2 - b)) hG2.le]
          ring
      _ = _ := by
          rw [hq, hk]
          unfold F
          rw [show Gamma (b + t) * √π * Gamma t * 2 ^ (-t) =
            Gamma (b + t) * (√π * Gamma t * 2 ^ (-t)) by ring, ENNReal.ofReal_mul hG5.le]
          ring
  have hF : ∫⁻ x, ENNReal.ofReal (exp (x / 2) * (√(1 + exp x))⁻¹) * F (√(1 + exp x)) =
      ENNReal.ofReal (2 ^ (-(2 * a - t))) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (1 / 2 * x) * (1 + exp x) ^ (-(a + 1 / 2)) *
        (exp ((1 / 2 - b) * y) * (1 + exp y) ^ (-(b + (1 / 2 - b)))) *
        (1 + √(1 + exp y) / √(1 + exp x)) ^ (-t)) := by
    rw [← lint_mul']
    refine lintegral_congr fun x => ?_
    unfold F
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← lint_mul (by positivity),
      ← lint_mul (by positivity)]
    refine lintegral_congr fun y => ?_
    have hx := one_add_exp_pos x
    have hy := one_add_exp_pos y
    have hu := sqrt_pos.2 hx
    have hw := sqrt_pos.2 hy
    have e1 : (1 + exp y) ^ (-(b + (1 / 2 - b))) = (√(1 + exp y))⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_neg hy.le]; congr 1; ring
    have e2 : (1 + exp x) ^ (-(a + 1 / 2)) =
        (√(1 + exp x))⁻¹ * √(1 + exp x) ^ (-(2 * a - t)) * √(1 + exp x) ^ (-t) := by
      rw [← rpow_neg_one, ← rpow_add hu, ← rpow_add hu, sqrt_eq_rpow, ← rpow_mul hx.le]
      congr 1; ring
    have e3 : (√(1 + exp y) + √(1 + exp x)) ^ (-t) =
        √(1 + exp x) ^ (-t) * (1 + √(1 + exp y) / √(1 + exp x)) ^ (-t) := by
      rw [← mul_rpow hu.le (by positivity)]; congr 1; field_simp; ring
    rw [e1, e2, e3, mul_rpow two_pos.le hu.le, show 1 / 2 * x = x / 2 by ring]
    congr 1; ring
  have hmain : ENNReal.ofReal (Gamma (2 * b + t)) *
      (ENNReal.ofReal (Gamma (a + b) * Gamma (a + b) * Gamma t * Gamma (1 / 2 - b)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (a * x) * (1 + exp x) ^ (-(a + b)) * (exp (a * y) * (1 + exp y) ^ (-(a + b))) *
        (exp x + exp y) ^ (-t))) = ENNReal.ofReal (Gamma (2 * b + t)) *
      (ENNReal.ofReal (Gamma (2 * a - t) * Gamma (b + t) * √π * Gamma t * 2 ^ (1 - 2 * a)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (1 / 2 * x) * (1 + exp x) ^ (-(a + 1 / 2)) *
        (exp ((1 / 2 - b) * y) * (1 + exp y) ^ (-(b + (1 / 2 - b)))) *
        (1 + √(1 + exp y) / √(1 + exp x)) ^ (-t))) := by
    calc _ = ENNReal.ofReal (Gamma t * Gamma (2 * b + t) * Gamma (1 / 2 - b)) *
          (ENNReal.ofReal (Gamma (a + b) * Gamma (a + b)) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            (exp (a * x) * (1 + exp x) ^ (-(a + b)) * (exp (a * y) * (1 + exp y) ^ (-(a + b))) *
              (exp x + exp y) ^ (-t))) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ = _ := by
          rw [sum_first hb0 ht hta, mul_left_comm, ← lint_mul']
          simp_rw [hv]
          rw [lint_mul', cosh_subst, hF, ← ENNReal.ofReal_ofNat 2]
          simp only [← mul_assoc]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show (1 : ℝ) - 2 * a = -t + 1 + -(2 * a - t) by ring, rpow_add two_pos,
            rpow_add two_pos, rpow_one]
          ring
  exact (ENNReal.mul_right_inj (by simpa using hG6) ENNReal.ofReal_ne_top).1 hmain

/-! ## The laws -/

/-- The normalizing constant of the beta and beta-prime densities. -/
noncomputable def gammaRatio (a b : ℝ) : ℝ :=
  Real.Gamma (a+b) / (Real.Gamma a * Real.Gamma b)

/-- The beta law with parameters `a` and `b`. -/
noncomputable def beta (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x ∧ x < 1 then gammaRatio a b * x^(a-1) * (1-x)^(b-1) else 0))

/-- The beta-prime law with parameters `a` and `b`. -/
noncomputable def betaPrime (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x then gammaRatio a b * x^(a-1) / (1+x)^(a+b) else 0))

private lemma gammaRatio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < gammaRatio a b :=
  div_pos (Gamma_pos_of_pos (add_pos ha hb)) (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))

/-- Integration against the beta-prime law in the coordinate `log x`. -/
private lemma lint_betaPrime (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂betaPrime a b = ∫⁻ x, ENNReal.ofReal
      (gammaRatio a b * (exp (a * x) * (1 + exp x) ^ (-(a + b)))) * f (exp x) := by
  unfold betaPrime
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal) hf]
  have h : ∀ x : ℝ, ((fun x => ENNReal.ofReal
      (if 0 < x then gammaRatio a b * x^(a-1) / (1+x)^(a+b) else 0)) * f) x =
      (Ioi (0 : ℝ)).indicator
        (fun x => ENNReal.ofReal (gammaRatio a b * x^(a-1) / (1+x)^(a+b)) * f x) x := by
    intro x
    by_cases hx : 0 < x <;> simp [indicator, hx]
  rw [lintegral_congr h, lintegral_indicator measurableSet_Ioi, lint_exp]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, rpow_neg (one_add_exp_pos x).le,
    exp_rpow, show a * x = x + x * (a - 1) by ring, exp_add]
  congr 2; ring

/-- Integration against the beta law in the coordinate `log ((1 - x) / x)`. -/
private lemma lint_beta (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂beta a b = ∫⁻ x, ENNReal.ofReal
      (gammaRatio a b * (exp (b * x) * (1 + exp x) ^ (-(a + b)))) * f ((1 + exp x)⁻¹) := by
  unfold beta
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const).ennreal_ofReal) hf]
  have h : ∀ x : ℝ, ((fun x => ENNReal.ofReal
      (if 0 < x ∧ x < 1 then gammaRatio a b * x^(a-1) * (1-x)^(b-1) else 0)) * f) x =
      (Ioo (0 : ℝ) 1).indicator
        (fun x => ENNReal.ofReal (gammaRatio a b * x^(a-1) * (1-x)^(b-1)) * f x) x := by
    intro x
    by_cases hx : 0 < x ∧ x < 1 <;> simp [indicator, hx]
  have hi := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => (1 + exp x)⁻¹)
    (f' := fun x => -exp x / (1 + exp x) ^ 2) MeasurableSet.univ
    (fun x _ => (((hasDerivAt_exp x).const_add 1).inv (one_add_exp_pos x).ne').hasDerivWithinAt)
    (fun x _ y _ h => exp_injective (add_left_cancel (inv_injective h)))
    (fun x => ENNReal.ofReal (gammaRatio a b * x^(a-1) * (1-x)^(b-1)) * f x)
  have hr : (fun x => (1 + exp x)⁻¹) '' univ = Ioo 0 1 := by
    ext v
    simp only [image_univ, mem_range, mem_Ioo]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨inv_pos.2 (one_add_exp_pos x), inv_lt_one_of_one_lt₀ (by linarith [exp_pos x])⟩
    · intro hv
      have : 0 < v⁻¹ - 1 := sub_pos.2 (one_lt_inv_iff₀.2 hv)
      exact ⟨log (v⁻¹ - 1), by rw [exp_log this]; simp⟩
  rw [hr, setLIntegral_univ] at hi
  rw [lintegral_congr h, lintegral_indicator measurableSet_Ioo, hi]
  refine lintegral_congr fun x => ?_
  have hx := one_add_exp_pos x
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), neg_div, abs_neg,
    abs_of_pos (by positivity), show 1 - (1 + exp x)⁻¹ = exp x * (1 + exp x)⁻¹ by field_simp; ring,
    mul_rpow (exp_pos _).le (by positivity), exp_rpow, inv_rpow hx.le, inv_rpow hx.le,
    ← rpow_neg hx.le, ← rpow_neg hx.le, show b * x = x + x * (b - 1) by ring, exp_add,
    show -(a + b) = -(2 : ℕ) + -(a - 1) + -(b - 1) by push_cast; ring, rpow_add hx, rpow_add hx,
    rpow_neg hx.le (2 : ℕ), rpow_natCast]
  congr 2; ring

/-- The beta-prime law is a probability measure. -/
theorem isProbabilityMeasure_betaPrime {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaPrime a b) := by
  constructor
  have hG := Gamma_pos_of_pos ha
  have hG' := Gamma_pos_of_pos hb
  have hG'' := Gamma_pos_of_pos (add_pos ha hb)
  rw [← lintegral_one, lint_betaPrime a b measurable_const]
  simp only [mul_one]
  rw [lint_mul (gammaRatio_pos ha hb).le, beta_log ha hb,
    ← ENNReal.ofReal_mul (gammaRatio_pos ha hb).le, ← ENNReal.ofReal_one]
  congr 1; unfold gammaRatio; field_simp

/-- The beta law is a probability measure. -/
theorem isProbabilityMeasure_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (beta a b) := by
  constructor
  have hG := Gamma_pos_of_pos ha
  have hG' := Gamma_pos_of_pos hb
  have hG'' := Gamma_pos_of_pos (add_pos ha hb)
  rw [← lintegral_one, lint_beta a b measurable_const]
  simp only [mul_one]
  rw [lint_mul (gammaRatio_pos ha hb).le, add_comm a b, beta_log hb ha,
    ← ENNReal.ofReal_mul (gammaRatio_pos ha hb).le, ← ENNReal.ofReal_one]
  congr 1; unfold gammaRatio; rw [add_comm b a]; field_simp

/-- The negative moments of the sum of two independent beta-prime variables. -/
private lemma transform_sum {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ z, ENNReal.ofReal (z ^ (-t)) ∂(((betaPrime a b).prod (betaPrime a b)).map
      (fun x : ℝ × ℝ => x.1 + x.2)) =
    ENNReal.ofReal (gammaRatio a b * gammaRatio a b) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (a * x) * (1 + exp x) ^ (-(a + b)) * (exp (a * y) * (1 + exp y) ^ (-(a + b))) *
        (exp x + exp y) ^ (-t)) := by
  have hR := gammaRatio_pos ha hb
  have := isProbabilityMeasure_betaPrime ha hb
  have hm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal ((x.1 + x.2) ^ (-t)) := by fun_prop
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ hm.aemeasurable,
    lint_betaPrime a b hm.lintegral_prod_right', ← lint_mul']
  refine lintegral_congr fun x => ?_
  have hx := one_add_exp_pos x
  dsimp only
  rw [lint_betaPrime a b (by fun_prop), ← lint_mul', ← lint_mul']
  refine lintegral_congr fun y => ?_
  have hy := one_add_exp_pos y
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The negative moments of the square-root factor. -/
private lemma transform_factor {a b t : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb : b < 1 / 2) :
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((1 + √(z.1 / z.2)) ^ (-t))
      ∂((beta a (1 / 2)).prod (beta b (1 / 2 - b))) =
    ENNReal.ofReal (gammaRatio a (1 / 2) * gammaRatio b (1 / 2 - b)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
      (exp (1 / 2 * x) * (1 + exp x) ^ (-(a + 1 / 2)) *
        (exp ((1 / 2 - b) * y) * (1 + exp y) ^ (-(b + (1 / 2 - b)))) *
        (1 + √(1 + exp y) / √(1 + exp x)) ^ (-t)) := by
  have hb' : 0 < 1 / 2 - b := by linarith
  have hR := gammaRatio_pos ha one_half_pos
  have hR' := gammaRatio_pos hb0 hb'
  have := isProbabilityMeasure_beta ha one_half_pos
  have := isProbabilityMeasure_beta hb0 hb'
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((1 + √(z.1 / z.2)) ^ (-t)) := by fun_prop
  rw [lintegral_prod _ hm.aemeasurable,
    lint_beta a (1 / 2) hm.lintegral_prod_right', ← lint_mul']
  refine lintegral_congr fun x => ?_
  have hx := one_add_exp_pos x
  dsimp only
  rw [lint_beta b (1 / 2 - b) (by fun_prop), ← lint_mul', ← lint_mul']
  refine lintegral_congr fun y => ?_
  have hy := one_add_exp_pos y
  rw [show (1 + exp x)⁻¹ / (1 + exp y)⁻¹ = (1 + exp y) / (1 + exp x) by field_simp,
    sqrt_div hy.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The negative moments of the beta-prime law. -/
private lemma transform_betaPrime {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hta : t < a) :
    ∫⁻ z, ENNReal.ofReal (z ^ (-t)) ∂betaPrime a b =
      ENNReal.ofReal (Gamma (a - t) * Gamma (b + t) / (Gamma a * Gamma b)) := by
  have hG := Gamma_pos_of_pos (add_pos ha hb)
  rw [lint_betaPrime a b (by fun_prop)]
  have h := beta_log (p := a - t) (q := b + t) (by linarith) (by linarith)
  rw [show a - t + (b + t) = a + b by ring] at h
  calc _ = ∫⁻ x, ENNReal.ofReal
        (gammaRatio a b * (exp ((a - t) * x) * (1 + exp x) ^ (-(a + b)))) := by
        refine lintegral_congr fun x => ?_
        have hx := one_add_exp_pos x
        have hR := gammaRatio_pos ha hb
        rw [← ENNReal.ofReal_mul (by positivity), exp_rpow,
          show (a - t) * x = a * x + x * -t by ring, exp_add]
        congr 1; ring
    _ = _ := by
        rw [lint_mul (gammaRatio_pos ha hb).le, h, ← ENNReal.ofReal_mul (gammaRatio_pos ha hb).le]
        congr 1; unfold gammaRatio; field_simp

/-- The beta-prime law lives on the positive half-line. -/
private lemma ae_pos_betaPrime (a b : ℝ) : ∀ᵐ x ∂betaPrime a b, 0 < x := by
  unfold betaPrime
  rw [ae_withDensity_iff
    ((Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal)]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  simp [h] at hx

/-- The negative moments of the product. -/
private lemma transform_product {a b t : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb : b < 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (z ^ (-t))
      ∂(((betaPrime (2 * a) b).prod ((beta a (1 / 2)).prod (beta b (1 / 2 - b)))).map
        (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + √(x.2.1 / x.2.2)))) =
    (∫⁻ z, ENNReal.ofReal (z ^ (-t)) ∂betaPrime (2 * a) b) *
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((1 + √(z.1 / z.2)) ^ (-t))
        ∂((beta a (1 / 2)).prod (beta b (1 / 2 - b))) := by
  have := isProbabilityMeasure_beta ha one_half_pos
  have := isProbabilityMeasure_beta hb0 (show 0 < 1 / 2 - b by linarith)
  have := isProbabilityMeasure_betaPrime (show 0 < 2 * a by linarith) hb0
  rw [lintegral_map (by fun_prop) (by fun_prop),
    ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
  apply lintegral_congr_ae
  have hpos : ∀ᵐ x ∂betaPrime (2 * a) b, 0 < x := ae_pos_betaPrime _ _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos] with z hz
  rw [← ENNReal.ofReal_mul (by positivity), mul_rpow hz.le (by positivity)]

/-- The two sides of the theorem have the same moments of every order `-t`, `0 < t < 2 a`. -/
private lemma transform_eq {a b t : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb : b < 1 / 2) (ht : 0 < t)
    (hta : t < 2 * a) :
    ∫⁻ z, ENNReal.ofReal (z ^ (-t)) ∂(((betaPrime a b).prod (betaPrime a b)).map
      (fun x : ℝ × ℝ => x.1 + x.2)) =
    ∫⁻ z, ENNReal.ofReal (z ^ (-t))
      ∂(((betaPrime (2 * a) b).prod ((beta a (1 / 2)).prod (beta b (1 / 2 - b)))).map
        (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + √(x.2.1 / x.2.2)))) := by
  have hb' : 0 < 1 / 2 - b := by linarith
  have g1 := Gamma_pos_of_pos ha
  have g2 := Gamma_pos_of_pos hb0
  have g3 := Gamma_pos_of_pos hb'
  have g4 := Gamma_pos_of_pos ht
  have g5 := Gamma_pos_of_pos (show 0 < a + b by linarith)
  have g6 := Gamma_pos_of_pos (show 0 < 2 * a by linarith)
  have g7 := Gamma_pos_of_pos (show 0 < 2 * a - t by linarith)
  have g8 := Gamma_pos_of_pos (show 0 < b + t by linarith)
  have g9 := Gamma_pos_of_pos (show 0 < a + 1 / 2 by linarith)
  have hR := gammaRatio_pos ha one_half_pos
  have hR' := gammaRatio_pos hb0 hb'
  have hR'' := gammaRatio_pos ha hb0
  have hc : ENNReal.ofReal (Gamma (a + b) * Gamma (a + b) * Gamma t * Gamma (1 / 2 - b)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).1 ?_
  rw [transform_sum ha hb0, transform_product ha hb0 hb,
    transform_betaPrime (by linarith) hb0 ht hta, transform_factor ha hb0 hb,
    mul_left_comm, sum_kernel hb0 hb ht hta]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hd := Gamma_mul_Gamma_add_half a
  have hd' : Gamma (2 * a) * 2 ^ (1 - 2 * a) = Gamma a * Gamma (a + 1 / 2) / √π := by
    rw [hd]; field_simp
  have h2 : (2 : ℝ) ^ (1 - 2 * a) = Gamma a * Gamma (a + 1 / 2) / √π / Gamma (2 * a) := by
    rw [← hd']; field_simp
  have hpi : √π ^ 2 = π := sq_sqrt pi_pos.le
  rw [h2]
  unfold gammaRatio
  rw [show b + (1 / 2 - b) = 1 / 2 by ring, Gamma_one_half_eq]
  generalize Gamma (1 / 2 - b) = g at *
  field_simp

/-! ## From moments to laws

`lift_freq`, `weight`, `weight_int`, `weight_fin`, `local_mgf_ext`, `log_lt_ext` and `powers_ext`
below are copied from the accepted Prove2Me solution
`Prove2MeSimonStableInfimum.convex_order` by the author `@soup`
(submission b1834127-f32b-445f-a9e6-a8c300a23868, Apache 2.0), where they are private. -/

/-- A property that holds near a real point holds frequently near it in the punctured plane. -/
private lemma lift_freq {P : ℂ → Prop} {t : ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝 t, P x) : ∃ᶠ z in 𝓝[≠] (t : ℂ), P z := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,
      (eventually_mem_nhdsWithin).mono fun x hx => Complex.ofReal_injective.ne hx⟩
  exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-- The measure `μ` tilted by the density `f`. -/
private noncomputable def weight {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

/-- Integration against a tilted measure. -/
private lemma weight_int {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (g : X → ℝ) :
    (∫ x, g x ∂weight μ f) = ∫ x, f x * g x ∂μ := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

/-- An integrable nonnegative density gives a finite measure. -/
private lemma weight_fin {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hi : Integrable f μ) (hp : ∀ x, 0 ≤ f x) : IsFiniteMeasure (weight μ f) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_ne_top

/-- Uniqueness from the generating function near `0`, by continuation to a vertical strip. -/
private lemma local_mgf_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t ∈ Ioo (-1/2:ℝ) (1/2), mgf id μ t = mgf id ν t ∧ 0 < mgf id μ t) :
    μ = ν := by
  let D := Ioo (-1/2:ℝ) (1/2)
  have h0 : (0:ℝ) ∈ D := by constructor <;> norm_num
  have ha (ρ : Measure ℝ) (hρ : ∀ t ∈ D, 0 < mgf id ρ t) :
      AnalyticOnNhd ℂ (complexMGF id ρ) (Complex.reLm ⁻¹' D) := by
    have hi : D ⊆ integrableExpSet id ρ := fun t ht =>
      Integrable.of_integral_ne_zero (hρ t ht).ne'
    exact fun z hz => analyticAt_complexMGF (interior_maximal hi isOpen_Ioo hz)
  have hμ := ha μ (fun t ht => (h t ht).2)
  have hν := ha ν (fun t ht => (h t ht).1 ▸ (h t ht).2)
  have he : EqOn (complexMGF id μ) (complexMGF id ν) (Complex.reLm ⁻¹' D) := by
    refine hμ.eqOn_of_preconnected_of_frequently_eq hν
      ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected
      (z₀ := (↑(0:ℝ) : ℂ)) h0 (lift_freq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, (h t ht).1]
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply he
  change ((t : ℂ) * Complex.I).re ∈ D
  simpa using h0

/-- Uniqueness from the generating function on `(0, 1)`, by tilting at the midpoint. -/
private lemma log_lt_ext {μ ν : Measure ℝ}
    (h : ∀ s ∈ Ioo (0:ℝ) 1, (∫ x, exp (s*x) ∂μ) = (∫ x, exp (s*x) ∂ν) ∧
      0 < ∫ x, exp (s*x) ∂μ) : μ = ν := by
  let w := fun x : ℝ => exp (1/2*x)
  let v := fun x : ℝ => exp (-(1/2*x))
  have hm : Measurable w := by unfold w; fun_prop
  have hw : ∀ x, 0 ≤ w x := fun _ => (exp_pos _).le
  have hm' (ρ : Measure ℝ) (t : ℝ) :
      mgf id (weight ρ w) t = ∫ x, exp ((1/2+t)*x) ∂ρ := by
    rw [mgf, weight_int hm hw]
    simp_rw [w, id_eq, ← exp_add, add_mul]
  have he (ρ : Measure ℝ) : weight (weight ρ w) v = ρ := by
    unfold weight
    rw [← withDensity_mul _ hm.ennreal_ofReal (by unfold v; fun_prop)]
    have hwv : (fun x => ENNReal.ofReal (w x)) * (fun x => ENNReal.ofReal (v x)) =
        (1 : ℝ → ℝ≥0∞) := by
      ext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hw x)]
      simp [w,v,← exp_add]
    rw [hwv, withDensity_one]
  obtain ⟨hmn,hp⟩ := h (1/2) (by constructor <;> norm_num)
  have hμ : IsFiniteMeasure (weight μ w) := weight_fin (.of_integral_ne_zero hp.ne') hw
  have hν : IsFiniteMeasure (weight ν w) :=
    weight_fin (.of_integral_ne_zero (hmn.symm.trans_ne hp.ne')) hw
  have heq : weight μ w = weight ν w := by
    apply local_mgf_ext
    intro t ht
    rw [hm', hm']
    exact h _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (he μ).symm.trans ((congrArg (fun ρ => weight ρ v) heq).trans (he ν))

/-- Uniqueness of positive laws from the moments of order `s`, `0 < s < 1`. -/
private lemma powers_ext {μ ν : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ s ∈ Ioo (0:ℝ) 1, (∫ x, x^s ∂μ) = (∫ x, x^s ∂ν) ∧ 0 < ∫ x, x^s ∂μ) :
    μ = ν := by
  have hlog (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) (s : ℝ) :
      (∫ y, exp (s*y) ∂ρ.map log) = ∫ x, x^s ∂ρ := by
    rw [integral_map measurable_log.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hρ] with x hx
    rw [rpow_def_of_pos hx, mul_comm]
  have he (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) : (ρ.map log).map exp = ρ := by
    rw [Measure.map_map measurable_exp measurable_log]
    exact (Measure.map_congr (hρ.mono fun x hx => exp_log hx)).trans Measure.map_id
  have hm : μ.map log = ν.map log := by
    apply log_lt_ext
    intro s hs
    rw [hlog μ hμ, hlog ν hν]
    exact h s hs
  rw [← he μ hμ, hm, he ν hν]

/-- Uniqueness of positive laws from finite moments of order `-t`, `0 < t < r`. -/
private lemma neg_powers_ext {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ t ∈ Ioo 0 r, ∫⁻ x, ENNReal.ofReal (x ^ (-t)) ∂μ = ∫⁻ x, ENNReal.ofReal (x ^ (-t)) ∂ν ∧
      ∫⁻ x, ENNReal.ofReal (x ^ (-t)) ∂μ ≠ ∞) : μ = ν := by
  have hm : Measurable fun x : ℝ => x ^ (-r) := by fun_prop
  have hm' : Measurable fun x : ℝ => x ^ (-r⁻¹) := by fun_prop
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) :
      (ρ.map fun x => x ^ (-r)).map (fun x => x ^ (-r⁻¹)) = ρ := by
    rw [Measure.map_map hm' hm]
    refine (Measure.map_congr (hρ.mono fun x hx => ?_)).trans Measure.map_id
    simp only [Function.comp, id]
    rw [← rpow_mul hx.le, neg_mul_neg, mul_inv_cancel₀ hr.ne', rpow_one]
  have hpos (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) : ∀ᵐ x ∂ρ.map fun x => x ^ (-r), 0 < x := by
    rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
    exact hρ.mono fun x hx => rpow_pos_of_pos hx _
  have hmom (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) (s : ℝ) :
      ∫ x, x ^ s ∂(ρ.map fun x => x ^ (-r)) =
        (∫⁻ x, ENNReal.ofReal (x ^ (-(s * r))) ∂ρ).toReal := by
    rw [integral_map hm.aemeasurable (by fun_prop),
      ← integral_eq_lintegral_of_nonneg_ae (hρ.mono fun x hx => (rpow_pos_of_pos hx _).le)
        (by fun_prop)]
    refine integral_congr_ae (hρ.mono fun x hx => ?_)
    simp only []
    rw [← rpow_mul hx.le]; congr 1; ring
  have heq : (μ.map fun x => x ^ (-r)) = ν.map fun x => x ^ (-r) := by
    refine powers_ext (hpos μ hμ) (hpos ν hν) fun s hs => ?_
    have ⟨h1, h2⟩ := h (s * r) ⟨mul_pos hs.1 hr, by nlinarith [hs.2]⟩
    rw [hmom μ hμ, hmom ν hν, h1]
    refine ⟨rfl, ENNReal.toReal_pos ?_ (h1 ▸ h2)⟩
    rw [← h1, Ne, lintegral_eq_zero_iff (by fun_prop)]
    intro h0
    have : ∀ᵐ _ ∂μ, False := by
      filter_upwards [h0, hμ] with x h3 hx
      exact (ENNReal.ofReal_pos.2 (rpow_pos_of_pos hx _)).ne' h3
    exact IsProbabilityMeasure.ne_zero μ (by simpa using this)
  rw [← hback μ hμ, heq, hback ν hν]

/-! ## The theorem -/

/-- The four laws in the theorem are probability measures. -/
theorem laws_isProbabilityMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b < 1/2) :
    IsProbabilityMeasure (betaPrime a b) ∧ IsProbabilityMeasure (betaPrime (2*a) b) ∧
      IsProbabilityMeasure (beta a (1/2)) ∧ IsProbabilityMeasure (beta b (1/2-b)) :=
  ⟨isProbabilityMeasure_betaPrime ha hb, isProbabilityMeasure_betaPrime (by linarith) hb,
    isProbabilityMeasure_beta ha one_half_pos, isProbabilityMeasure_beta hb (by linarith)⟩

/-- **Conjecture 1 of Ferreira and Simon.** For every `a > 0` and `0 < b < 1/2`, the sum of two
independent beta-prime variables with parameters `a, b` has the law of
`X * (1 + √(U / V))`, where `X`, `U`, `V` are independent, `X` is beta-prime with parameters
`2 a, b`, `U` is beta with parameters `a, 1/2`, and `V` is beta with parameters `b, 1/2 - b`. -/
theorem self_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1/2) :
    MeasureTheory.Measure.map (fun x : ℝ × ℝ => x.1 + x.2)
      ((betaPrime a b).prod (betaPrime a b)) =
    MeasureTheory.Measure.map (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + Real.sqrt (x.2.1/x.2.2)))
      ((betaPrime (2*a) b).prod ((beta a (1/2)).prod (beta b (1/2-b)))) := by
  obtain ⟨hprob1, hprob2, hprob3, hprob4⟩ := laws_isProbabilityMeasure ha hb hb'
  haveI := hprob1
  haveI := hprob2
  haveI := hprob3
  haveI := hprob4
  have hm : Measurable fun x : ℝ × ℝ => x.1 + x.2 := by fun_prop
  have hm' : Measurable fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + √(x.2.1 / x.2.2)) := by fun_prop
  haveI hpμ : IsProbabilityMeasure (Measure.map (fun x : ℝ × ℝ => x.1 + x.2)
      ((betaPrime a b).prod (betaPrime a b))) := Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI hpν : IsProbabilityMeasure (Measure.map
      (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + Real.sqrt (x.2.1 / x.2.2)))
      ((betaPrime (2 * a) b).prod ((beta a (1 / 2)).prod (beta b (1 / 2 - b))))) :=
    Measure.isProbabilityMeasure_map hm'.aemeasurable
  refine neg_powers_ext (r := 2 * a) (by linarith) ?_ ?_ fun t ht => ⟨?_, ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_betaPrime a b),
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_betaPrime a b)] with z h1 h2
    exact add_pos h1 h2
  · rw [ae_map_iff hm'.aemeasurable measurableSet_Ioi]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_betaPrime (2 * a) b)] with z h1
    exact mul_pos h1 (by positivity)
  · exact transform_eq ha hb hb' ht.1 ht.2
  · rw [transform_eq ha hb hb' ht.1 ht.2, transform_product ha hb hb',
      transform_betaPrime (by linarith) hb ht.1 ht.2]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc _ ≤ ∫⁻ _ : ℝ × ℝ, 1 ∂((beta a (1 / 2)).prod (beta b (1 / 2 - b))) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (rpow_le_one_of_one_le_of_nonpos
            (by linarith [sqrt_nonneg (z.1 / z.2)]) (by linarith [ht.1]))
      _ = 1 := by rw [lintegral_one, measure_univ]

end FerreiraSimonBetaPrime

theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1 / 2) :
    MeasureTheory.Measure.map (fun x : ℝ × ℝ => x.1 + x.2)
      ((Prove2MeBetaPrimeConvolution.betaPrime a b).prod
        (Prove2MeBetaPrimeConvolution.betaPrime a b)) =
    MeasureTheory.Measure.map (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + Real.sqrt (x.2.1/x.2.2)))
      ((Prove2MeBetaPrimeConvolution.betaPrime (2*a) b).prod
        ((Prove2MeBetaPrimeConvolution.beta a (1/2)).prod
          (Prove2MeBetaPrimeConvolution.beta b (1/2-b)))) := by
  exact FerreiraSimonBetaPrime.self_convolution a b ha hb hb'
