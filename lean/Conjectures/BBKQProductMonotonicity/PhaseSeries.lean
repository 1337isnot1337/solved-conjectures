import Conjectures.BBKQProductMonotonicity.Phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

/-!
# The partial fraction series for the phase

The series behind Lemma 5.5 (ii) of the written proof, in the form of the partial fractions of the
hyperbolic cotangent.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- The partial fractions of the real part of `coth (v + i y)`. -/
theorem hasSum_re_coth {v : ℝ} (hv : 0 < v) (y : ℝ) :
    HasSum (fun n : ℕ => v / (v ^ 2 + (y + π * (n + 1)) ^ 2) + v / (v ^ 2 + (y - π * (n + 1)) ^ 2))
      (sinh v * cosh v / (sinh v ^ 2 + sin y ^ 2) - v / (v ^ 2 + y ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hS : 0 < sinh v := sinh_pos_iff.2 hv
  set w : ℂ := (-y : ℝ) + v * Complex.I with hw
  have hwx : (π : ℂ) * (w / π) = w := by field_simp
  have him : (w / π).im = v / π := by simp [hw]
  have hx : w / π ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have h1 := congrArg Complex.im hn
    rw [him, Complex.intCast_im] at h1
    have : 0 < v / π := by positivity
    linarith
  have h1 := (summable_cotTerm hx).hasSum
  have h2 : ∑' n, cotTerm (w / π) n = π * Complex.cot (π * (w / π)) - 1 / (w / π) := by
    rw [cot_series_rep' hx]
  rw [h2, hwx] at h1
  have key : ∀ a : ℝ, (Complex.I / ((a : ℂ) + v * Complex.I)).re = v / (v ^ 2 + a ^ 2) := by
    intro a
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have h3 := Complex.hasSum_re (h1.mul_left (Complex.I / π))
  convert h3 using 1
  · funext n
    have e1 : Complex.I / π * cotTerm (w / π) n =
        Complex.I / (((-(y + π * (n + 1)) : ℝ) : ℂ) + v * Complex.I) +
          Complex.I / (((-(y - π * (n + 1)) : ℝ) : ℂ) + v * Complex.I) := by
      have e0 : ∀ c : ℂ, (π : ℂ) * (w / π + c) = w + π * c := fun c => by rw [mul_add, hwx]
      have e2 : ((-(y + π * (n + 1)) : ℝ) : ℂ) + v * Complex.I = π * (w / π - (n + 1)) := by
        rw [sub_eq_add_neg, e0, hw]; push_cast; ring
      have e3 : ((-(y - π * (n + 1)) : ℝ) : ℂ) + v * Complex.I = π * (w / π + (n + 1)) := by
        rw [e0, hw]; push_cast; ring
      rw [e2, e3, cotTerm, mul_add, div_mul_div_comm, div_mul_div_comm, mul_one]
    rw [e1, Complex.add_re, key, key, neg_sq, neg_sq]
  · have hw' : w = ((v : ℂ) + y * Complex.I) * Complex.I := by
      rw [hw, add_mul, mul_assoc, Complex.I_mul_I]; push_cast; ring
    have hw0 : w ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp [hw] at this
      linarith
    have e1 : Complex.I / π * (π * Complex.cot w - 1 / (w / π)) =
        Complex.cosh (v + y * Complex.I) / Complex.sinh (v + y * Complex.I) - Complex.I / w := by
      rw [Complex.cot, hw', Complex.cos_mul_I, Complex.sin_mul_I, ← hw']
      have hI := Complex.I_ne_zero
      field_simp
    rw [e1, Complex.sub_re, hw, key, neg_sq, Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I,
      Complex.sinh_mul_I]
    congr 1
    have e2 : Complex.cosh v * Complex.cos y + Complex.sinh v * (Complex.sin y * Complex.I) =
        ⟨cosh v * cos y, sinh v * sin y⟩ := by
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      apply Complex.ext <;> simp [-Complex.ofReal_sinh, -Complex.ofReal_cosh, -Complex.ofReal_sin,
        -Complex.ofReal_cos]
    have e3 : Complex.sinh v * Complex.cos y + Complex.cosh v * (Complex.sin y * Complex.I) =
        ⟨sinh v * cos y, cosh v * sin y⟩ := by
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      apply Complex.ext <;> simp [-Complex.ofReal_sinh, -Complex.ofReal_cosh, -Complex.ofReal_sin,
        -Complex.ofReal_cos]
    have h4 : (sinh v * cos y) * (sinh v * cos y) + (cosh v * sin y) * (cosh v * sin y) =
        sinh v ^ 2 + sin y ^ 2 := by
      linear_combination (sin y ^ 2) * cosh_sq v + (sinh v ^ 2) * sin_sq_add_cos_sq y
    rw [e2, e3, Complex.div_re, Complex.normSq_mk, h4, ← add_div]
    congr 1
    linear_combination (-(sinh v * cosh v)) * sin_sq_add_cos_sq y

/-- The bounds for one partial fraction. -/
theorem fraction_bounds {v y N : ℝ} (hv : 0 < v) (hy : 0 ≤ y) (hN : 3.14 ≤ N) (hv' : v ≤ 2.02)
    (hy' : y ≤ 1.5141) :
    0 ≤ v / (v ^ 2 + (y + N) ^ 2) + v / (v ^ 2 + (y - N) ^ 2) - 2 * (v / (v ^ 2 + N ^ 2)) ∧
      v / (v ^ 2 + (y + N) ^ 2) + v / (v ^ 2 + (y - N) ^ 2) - 2 * (v / (v ^ 2 + N ^ 2)) ≤
        v * (2 * y ^ 2 * (3 * N ^ 2 - y ^ 2) / (N ^ 2 * (N ^ 2 - y ^ 2) ^ 2)) := by
  have hNy : 0 < N - y := by linarith
  have h1 : 0 < N ^ 2 - y ^ 2 := by nlinarith
  have h2 : 0 ≤ 3 * N ^ 2 - v ^ 2 - y ^ 2 := by nlinarith
  have hp : 0 < v ^ 2 + (y - N) ^ 2 := by positivity
  have hq : 0 < v ^ 2 + (y + N) ^ 2 := by positivity
  have e : v / (v ^ 2 + (y + N) ^ 2) + v / (v ^ 2 + (y - N) ^ 2) - 2 * (v / (v ^ 2 + N ^ 2)) =
      v * (2 * y ^ 2 * (3 * N ^ 2 - v ^ 2 - y ^ 2) /
        ((v ^ 2 + N ^ 2) * ((v ^ 2 + (y + N) ^ 2) * (v ^ 2 + (y - N) ^ 2)))) := by
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ hv.le⟩
  have hN0 : 0 < N := by linarith
  have h3 : (N ^ 2 - y ^ 2) ^ 2 ≤ (v ^ 2 + (y + N) ^ 2) * (v ^ 2 + (y - N) ^ 2) := by
    have : 0 ≤ v ^ 2 * (v ^ 2 + (y + N) ^ 2 + (y - N) ^ 2) := by positivity
    nlinarith
  have h4 : 0 ≤ 3 * N ^ 2 - y ^ 2 := by nlinarith [sq_nonneg v]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg v]) (by positivity)
  · exact mul_le_mul (by nlinarith [sq_nonneg v]) h3 (by positivity) (by positivity)

/-- The majorant of the derivative of the phase of one factor. -/
noncomputable def phaseMajor (y : ℝ) : ℝ :=
  2 * y ^ 2 * (3 * π ^ 2 - y ^ 2) / (π ^ 2 * (π ^ 2 - y ^ 2) ^ 2) +
    6.64 * (1 / 90 - 1 / π ^ 4) * y ^ 2

/-- The bounds for the derivative of the phase of one factor. -/
theorem phase_bounds {v y : ℝ} (hv : 0 < v) (hv' : v ≤ 2.02) (hy : 0 ≤ y) (hy' : y ≤ 1.5141) :
    0 ≤ y ^ 2 / (v ^ 2 + y ^ 2) -
        v * cosh v / sinh v * (sin y ^ 2 / (sinh v ^ 2 + sin y ^ 2)) ∧
      y ^ 2 / (v ^ 2 + y ^ 2) -
        v * cosh v / sinh v * (sin y ^ 2 / (sinh v ^ 2 + sin y ^ 2)) ≤ v * (v * phaseMajor y) := by
  have hS : 0 < sinh v := sinh_pos_iff.2 hv
  have hπ := pi_gt_d2
  have h0 := hasSum_re_coth hv 0
  have h1 := (hasSum_re_coth hv y).sub h0
  have e1 : y ^ 2 / (v ^ 2 + y ^ 2) -
      v * cosh v / sinh v * (sin y ^ 2 / (sinh v ^ 2 + sin y ^ 2)) =
      v * (sinh v * cosh v / (sinh v ^ 2 + sin y ^ 2) - v / (v ^ 2 + y ^ 2) -
        (sinh v * cosh v / (sinh v ^ 2 + sin 0 ^ 2) - v / (v ^ 2 + 0 ^ 2))) := by
    rw [sin_zero]
    field_simp
    ring
  have h2 : ∀ n : ℕ, 0 ≤ v / (v ^ 2 + (y + π * (n + 1)) ^ 2) + v / (v ^ 2 + (y - π * (n + 1)) ^ 2) -
      (v / (v ^ 2 + (0 + π * (n + 1)) ^ 2) + v / (v ^ 2 + (0 - π * (n + 1)) ^ 2)) ∧
      v / (v ^ 2 + (y + π * (n + 1)) ^ 2) + v / (v ^ 2 + (y - π * (n + 1)) ^ 2) -
      (v / (v ^ 2 + (0 + π * (n + 1)) ^ 2) + v / (v ^ 2 + (0 - π * (n + 1)) ^ 2)) ≤
      v * (2 * y ^ 2 * (3 * (π * (n + 1)) ^ 2 - y ^ 2) /
        ((π * (n + 1)) ^ 2 * ((π * (n + 1)) ^ 2 - y ^ 2) ^ 2)) := fun n => by
    have hN : 3.14 ≤ π * (n + 1) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := fraction_bounds hv hy hN hv' hy'
    rwa [zero_add, zero_sub, neg_sq, ← two_mul]
  rw [e1]
  refine ⟨mul_nonneg hv.le (h1.nonneg fun n => (h2 n).1), mul_le_mul_of_nonneg_left ?_ hv.le⟩
  have hz := hasSum_zeta_four
  rw [← hasSum_nat_add_iff' 2] at hz
  rw [← hasSum_nat_add_iff' 1] at h1
  have h3 := hasSum_le (fun n : ℕ => ?_) h1 (hz.mul_left (v * (6.64 * y ^ 2 / π ^ 4)))
  · have h4 := (h2 0).2
    simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add, mul_one] at h3 h4
    have e2 : v * (6.64 * y ^ 2 / π ^ 4) * (π ^ 4 / 90 - (1 / 0 ^ 4 + 1 / 1 ^ 4)) =
        v * (6.64 * (1 / 90 - 1 / π ^ 4) * y ^ 2) := by
      norm_num
      field_simp
    rw [e2] at h3
    rw [phaseMajor, mul_add]
    linarith
  · refine (h2 (n + 1)).2.trans ?_
    rw [mul_assoc v]
    refine mul_le_mul_of_nonneg_left ?_ hv.le
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    have hN : 6.28 ≤ π * (n + 2) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e3 : 6.64 * y ^ 2 / π ^ 4 * (1 / ((n : ℝ) + 2) ^ 4) = 2 * y ^ 2 * 3.32 / (π * (n + 2)) ^ 4 := by
      field_simp
      ring
    rw [e3]
    generalize π * ((n : ℝ) + 2) = N at hN
    have h5 : y ^ 2 ≤ 0.05815 * N ^ 2 := by nlinarith
    have h6 : 39 ≤ N ^ 2 := by nlinarith
    have h7 : 0 ≤ y ^ 2 := sq_nonneg y
    rw [show N ^ 4 = (N ^ 2) ^ 2 by ring]
    generalize N ^ 2 = M at *
    generalize y ^ 2 = p at *
    have h8 : 0 < M - p := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 : (3 * M - p) * M ≤ 3.32 * (M - p) ^ 2 := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 * p * M by positivity)
    linarith

/-- The antiderivative of `phaseMajor`. -/
noncomputable def phaseMajorInt (y : ℝ) : ℝ :=
  2 * y ^ 3 / (π ^ 2 * (π ^ 2 - y ^ 2)) + 6.64 / 3 * (1 / 90 - 1 / π ^ 4) * y ^ 3

theorem hasDerivAt_phaseMajorInt {y : ℝ} (h : π ^ 2 - y ^ 2 ≠ 0) :
    HasDerivAt phaseMajorInt (phaseMajor y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * y ^ 2) y := by simpa using hasDerivAt_pow 3 y
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  refine (((h1.const_mul 2).div ((h2.const_sub (π ^ 2)).const_mul (π ^ 2)) (by positivity)).add
    (h1.const_mul (6.64 / 3 * (1 / 90 - 1 / π ^ 4)))).congr_deriv ?_
  rw [phaseMajor]
  congr 1
  · field_simp
    ring
  · ring

theorem phaseMajorInt_le {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1.5141) :
    phaseMajorInt y ≤ 1.29 / 45 * y ^ 3 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have h3 : 9.8695 ≤ π ^ 2 := by nlinarith
  have h4 : π ^ 2 ≤ 9.8697 := by nlinarith
  have h5 : y ^ 2 ≤ 2.2926 := by nlinarith
  have h6 : 2 / (π ^ 2 * (π ^ 2 - y ^ 2)) ≤ 0.026746 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have h7 : 0.010265 ≤ 1 / π ^ 4 := by
    rw [le_div_iff₀ (by positivity), show π ^ 4 = (π ^ 2) ^ 2 by ring]
    nlinarith
  have e : phaseMajorInt y = (2 / (π ^ 2 * (π ^ 2 - y ^ 2)) + 6.64 / 3 * (1 / 90 - 1 / π ^ 4)) * y ^ 3 := by
    rw [phaseMajorInt]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith

end BBKQProductMonotonicity
