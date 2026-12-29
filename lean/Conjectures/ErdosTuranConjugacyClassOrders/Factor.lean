import Conjectures.ErdosTuranConjugacyClassOrders.Model
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One geometric factor of the characteristic function

The logarithm `F(x, α) = ∑_{j ≥ 1} x^j (e^{ijα} - 1) / j` of the characteristic function of a
geometric variable, its Taylor expansion at `α = 0` and the sign of its real part.
-/

open Real Filter Topology

namespace ErdosTuranConjugacyClassOrders

lemma norm_exp_taylor (u : ℝ) :
    ‖Complex.exp (Complex.I * u) - 1 - Complex.I * u + (u : ℂ) ^ 2 / 2‖ ≤ 4 * |u| ^ 3 := by
  by_cases h : |u| ≤ 1
  · have hn : ‖Complex.I * (u : ℂ)‖ = |u| := by simp
    have := Complex.exp_bound (x := Complex.I * u) (by rw [hn]; exact h) (n := 3) (by norm_num)
    rw [hn] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    have e : Complex.exp (Complex.I * u) - 1 - Complex.I * u + (u : ℂ) ^ 2 / 2 =
        Complex.exp (Complex.I * u) - (0 + (Complex.I * u) ^ 0 / (Nat.factorial 0 : ℕ) +
          (Complex.I * u) ^ 1 / (Nat.factorial 1 : ℕ) +
          (Complex.I * u) ^ 2 / (Nat.factorial 2 : ℕ)) := by
      simp [Nat.factorial, mul_pow, Complex.I_sq]; ring
    rw [e]
    refine this.trans ?_
    have h3 : (0 : ℝ) ≤ |u| ^ 3 := by positivity
    norm_num [Nat.factorial] at this ⊢
    nlinarith
  · push Not at h
    have h1 : ‖Complex.exp (Complex.I * u)‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I u
    have h2 : ‖Complex.exp (Complex.I * u) - 1 - Complex.I * u + (u : ℂ) ^ 2 / 2‖ ≤
        1 + 1 + |u| + |u| ^ 2 / 2 := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)) ?_
      · rw [h1]; simp
      · simp
      · simp
    have h4 : |u| ≤ |u| ^ 3 := by nlinarith [sq_nonneg (|u|), mul_pos (by linarith : 0 < |u|) (by linarith : 0 < |u|)]
    have h5 : |u| ^ 2 ≤ |u| ^ 3 := by nlinarith [sq_nonneg (|u|)]
    linarith

/-- The logarithm of the characteristic function of a geometric variable. -/
noncomputable def logFactor (x α : ℝ) : ℂ :=
  -Complex.log (1 - x * Complex.exp (Complex.I * α)) + Complex.log (1 - x)

section
variable {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (α : ℝ)
include hx0 hx1

omit hx1 in
lemma norm_mul_exp : ‖(x : ℂ) * Complex.exp (Complex.I * α)‖ = x := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  simp [abs_of_pos hx0]

lemma one_sub_ne : (1 : ℂ) - x * Complex.exp (Complex.I * α) ≠ 0 := by
  intro h
  have := norm_mul_exp hx0 α
  rw [← sub_eq_zero.1 h] at this
  simp at this; linarith

lemma exp_logFactor : Complex.exp (logFactor x α) =
    (1 - x) / (1 - x * Complex.exp (Complex.I * α)) := by
  have h1 : (1 : ℂ) - x ≠ 0 := by
    exact_mod_cast (by linarith : (1 : ℝ) - x ≠ 0)
  rw [logFactor, Complex.exp_add, Complex.exp_neg, Complex.exp_log (one_sub_ne hx0 hx1 α),
    Complex.exp_log h1]
  field_simp

lemma hasSum_logFactor : HasSum (fun n : ℕ => (x : ℂ) ^ n / n *
    (Complex.exp (Complex.I * ((n * α : ℝ) : ℂ)) - 1)) (logFactor x α) := by
  have h1 := Complex.hasSum_taylorSeries_neg_log (z := x * Complex.exp (Complex.I * α))
    (by rw [norm_mul_exp hx0]; exact hx1)
  have h2 := Complex.hasSum_taylorSeries_neg_log (z := (x : ℂ))
    (by simpa [abs_of_pos hx0] using hx1)
  have h3 := h1.sub h2
  rw [sub_neg_eq_add] at h3
  refine h3.congr_fun fun n => ?_
  have : Complex.exp (Complex.I * α) ^ n = Complex.exp (Complex.I * ((n * α : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, this]; ring

/-- Second-order Taylor expansion of one factor. -/
lemma logFactor_taylor : ‖logFactor x α - Complex.I * (α * (x / (1 - x)) : ℝ) +
    ((α ^ 2 * (x / (1 - x) ^ 2) / 2 : ℝ) : ℂ)‖ ≤ 8 * |α| ^ 3 * (x / (1 - x) ^ 3) := by
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hy : 0 < 1 - x := by linarith
  have s1 : HasSum (fun n : ℕ => if n = 0 then 0 else x ^ n) (x / (1 - x)) := by
    have := (hasSum_geometric_of_norm_lt_one hn)
    rw [← hasSum_nat_add_iff' 1] at this
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false, ite_true, sub_zero] at this ⊢
    convert this using 1
    field_simp; ring
  have s2 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have s3 := hasSum_sq_mul_geometric_of_norm_lt_one hn
  have c1 := (Complex.hasSum_ofReal.2 (s1.mul_left α)).mul_left Complex.I
  have c2 := Complex.hasSum_ofReal.2 ((s2.mul_left (α ^ 2)).div_const 2)
  have h := ((hasSum_logFactor hx0 hx1 α).sub c1).add c2
  have hb : ∀ n : ℕ, ‖(x : ℂ) ^ n / n * (Complex.exp (Complex.I * ((n * α : ℝ) : ℂ)) - 1) -
      Complex.I * ((α * (if n = 0 then 0 else x ^ n) : ℝ) : ℂ) +
      ((α ^ 2 * (n * x ^ n) / 2 : ℝ) : ℂ)‖ ≤ 4 * |α| ^ 3 * ((n : ℝ) ^ 2 * x ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hn'' : (0 : ℝ) < n := by exact_mod_cast hn0
    have e : (x : ℂ) ^ n / n * (Complex.exp (Complex.I * ((n * α : ℝ) : ℂ)) - 1) -
      Complex.I * ((α * (if n = 0 then 0 else x ^ n) : ℝ) : ℂ) +
      ((α ^ 2 * (n * x ^ n) / 2 : ℝ) : ℂ) = ((x ^ n / n : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((n * α : ℝ) : ℂ)) - 1 - Complex.I * ((n * α : ℝ) : ℂ) +
          (((n * α : ℝ) : ℂ)) ^ 2 / 2) := by
      rw [ite_eq_right hn0.ne']; push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc x ^ n / n * _ ≤ x ^ n / n * (4 * |n * α| ^ 3) := by
          gcongr; exact norm_exp_taylor _
      _ = _ := by rw [abs_mul, abs_of_pos hn'']; field_simp
  have h2 := tsum_of_norm_bounded (s3.mul_left (4 * |α| ^ 3)) hb
  rw [h.tsum_eq] at h2
  refine h2.trans ?_
  rw [show 8 * |α| ^ 3 * (x / (1 - x) ^ 3) = 4 * |α| ^ 3 * (2 * x / (1 - x) ^ 3) by ring]
  have h4 : x * (1 + x) ≤ 2 * x := by nlinarith
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 (by positivity)) (by positivity)

/-- The real part of one factor is at most `-x (1 - cos α)`. -/
lemma re_logFactor_le : (logFactor x α).re ≤ -(x * (1 - Real.cos α)) := by
  have h := Complex.hasSum_re (hasSum_logFactor hx0 hx1 α)
  have e : ∀ n : ℕ, ((x : ℂ) ^ n / n * (Complex.exp (Complex.I * ((n * α : ℝ) : ℂ)) - 1)).re =
      -(x ^ n / n * (1 - Real.cos (n * α))) := by
    intro n
    rw [show (x : ℂ) ^ n / n = ((x ^ n / n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      mul_comm Complex.I, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    ring
  simp only [e] at h
  have h1 := h.neg
  simp only [neg_neg] at h1
  have h2 := h1.summable.le_tsum 1 (fun n _ => mul_nonneg (by positivity)
    (by linarith [Real.cos_le_one (n * α)]))
  rw [h1.tsum_eq] at h2
  simp at h2
  linarith

end

end ErdosTuranConjugacyClassOrders
