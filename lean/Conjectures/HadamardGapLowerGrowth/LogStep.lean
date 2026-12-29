import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# A concave function of the logarithm

This file contains Lemma 2 of the written proof and the mean value inequality for one step of
Section 2. The function `U t = √(1 + log⁺ t)` does not increase in the mean when a large complex
number `z` is perturbed by a random term `w` whose moments are those of a lacunary sum. In
particular the means of `w` and of the complex square `w ^ 2` are small.
-/

open MeasureTheory Real Complex Filter Topology

namespace HadamardGapLowerGrowth

/-- `U(t) = √(1 + log⁺ t)`. -/
noncomputable def U (t : ℝ) : ℝ := √(1 + log⁺ t)

lemma continuous_U : Continuous U :=
  (continuous_const.add Real.continuous_posLog).sqrt

lemma one_le_U (t : ℝ) : 1 ≤ U t := by
  rw [U, Real.one_le_sqrt]; linarith [Real.posLog_nonneg (x := t)]

lemma U_mono {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) : U s ≤ U t := by
  unfold U; gcongr; linarith

lemma tendsto_U : Tendsto U atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ ?_)
  exact tendsto_atTop_mono (fun t => le_max_right 0 (Real.log t)) Real.tendsto_log_atTop

lemma U_eq {t : ℝ} (h : 1 ≤ t) : U t = √(1 + Real.log t) := by
  rw [U, Real.posLog_eq_log (by rwa [abs_of_nonneg (by linarith)])]

/-- The third order Taylor bound for the square root at `r²`. -/
lemma sqrt_add_le {r ρ : ℝ} (hr : 0 < r) (h : 0 ≤ r ^ 2 + ρ) :
    √(r ^ 2 + ρ) ≤ r + ρ / (2 * r) - ρ ^ 2 / (8 * r ^ 3) + ρ ^ 3 / (16 * r ^ 5) := by
  obtain ⟨x, rfl⟩ : ∃ x, ρ = r ^ 2 * x := ⟨ρ / r ^ 2, by field_simp⟩
  have hx : -1 ≤ x := by
    have : 0 ≤ r ^ 2 * (1 + x) := by linarith
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have e : r + r ^ 2 * x / (2 * r) - (r ^ 2 * x) ^ 2 / (8 * r ^ 3) + (r ^ 2 * x) ^ 3 / (16 * r ^ 5)
      = r * (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) := by field_simp
  rw [e]
  have hp : 0 ≤ 1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (sq_nonneg (x - 2)),
      sq_nonneg (x - 2), sq_nonneg x]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr.le hp, ?_⟩
  have h2 : 1 + x ≤ (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2 := by
    have : (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2 - (1 + x)
        = x ^ 4 * ((x / 16 - 1 / 8) ^ 2 + 1 / 16) := by ring
    have h3 : 0 ≤ x ^ 4 * ((x / 16 - 1 / 8) ^ 2 + 1 / 16) := by positivity
    linarith
  calc r ^ 2 + r ^ 2 * x = r ^ 2 * (1 + x) := by ring
    _ ≤ r ^ 2 * (1 + x / 2 - x ^ 2 / 8 + x ^ 3 / 16) ^ 2 := by gcongr
    _ = _ := by ring

lemma logTaylor_three (ζ : ℂ) : logTaylor 3 ζ = ζ - ζ ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]; ring

/-- `log |1 + ζ|` up to the third order. -/
lemma abs_log_sub_le {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 2) :
    |Real.log ‖1 + ζ‖ - (ζ - ζ ^ 2 / 2).re| ≤ ‖ζ‖ ^ 3 := by
  have h1 := Complex.norm_log_sub_logTaylor_le 2 (z := ζ) (by linarith)
  rw [logTaylor_three] at h1
  rw [← Complex.log_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h1.trans ?_)
  have h2 : (1 - ‖ζ‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h3 : 0 ≤ ‖ζ‖ ^ 3 := by positivity
  norm_num
  calc _ ≤ ‖ζ‖ ^ 3 * 2 / 3 := by gcongr
    _ ≤ _ := by linarith

lemma near_ineq {r ρ x y t : ℝ} (hr1 : 1 ≤ r) (ht0 : 0 ≤ t) (h : t ≤ 1 / 2) (hx : |x| ≤ t)
    (hy : |y| ≤ t ^ 2) (h1 : |ρ - (x - y / 2)| ≤ t ^ 3) :
    r + ρ / (2 * r) - ρ ^ 2 / (8 * r ^ 3) + ρ ^ 3 / (16 * r ^ 5)
      ≤ r + 1 / (2 * r) * (x - y / 2) - 1 / (8 * r ^ 3) * x ^ 2 + 11 * t ^ 3 := by
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have hr5 : 1 ≤ r ^ 5 := one_le_pow₀ hr1
  have hi1 : 1 / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hi3 : 1 / (8 * r ^ 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hi5 : 1 / (16 * r ^ 5) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hp1 : 0 ≤ 1 / (2 * r) := by positivity
  have hp3 : 0 ≤ 1 / (8 * r ^ 3) := by positivity
  have hp5 : 0 ≤ 1 / (16 * r ^ 5) := by positivity
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ht23 : t ^ 3 ≤ t ^ 2 / 2 := by nlinarith [sq_nonneg t]
  have ht12 : t ^ 2 ≤ t / 2 := by nlinarith
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 hx
  have b3 := abs_le.1 hy
  have c1 : ρ ≤ (x - y / 2) + t ^ 3 := by linarith
  have hτ : |ρ - x| ≤ t ^ 2 := by rw [abs_le]; constructor <;> linarith
  have c2 : x ^ 2 - 2 * t ^ 3 ≤ ρ ^ 2 := by
    have h5 : |x * (ρ - x)| ≤ t * t ^ 2 := by rw [abs_mul]; gcongr
    have := (abs_le.1 h5).1
    nlinarith [sq_nonneg (ρ - x)]
  have hρ2 : |ρ| ≤ 2 * t := by
    have := abs_le.1 hτ
    rw [abs_le]; constructor <;> linarith
  have c3 : ρ ^ 3 ≤ 8 * t ^ 3 := by
    calc ρ ^ 3 ≤ |ρ ^ 3| := le_abs_self _
      _ = |ρ| ^ 3 := abs_pow _ _
      _ ≤ (2 * t) ^ 3 := by gcongr
      _ = _ := by ring
  have d1 := mul_le_mul_of_nonneg_left c1 hp1
  have d2 := mul_le_mul_of_nonneg_left c2 hp3
  have d3 := mul_le_mul_of_nonneg_left c3 hp5
  have e1 := mul_le_mul_of_nonneg_right hi1 ht3
  have e3 := mul_le_mul_of_nonneg_right hi3 ht3
  have e5 := mul_le_mul_of_nonneg_right hi5 ht3
  have f1 : ρ / (2 * r) = 1 / (2 * r) * ρ := by ring
  have f2 : ρ ^ 2 / (8 * r ^ 3) = 1 / (8 * r ^ 3) * ρ ^ 2 := by ring
  have f3 : ρ ^ 3 / (16 * r ^ 5) = 1 / (16 * r ^ 5) * ρ ^ 3 := by ring
  rw [f1, f2, f3]
  linarith

lemma far_ineq {r x y t : ℝ} (hr1 : 1 ≤ r) (h : 1 / 2 < t) (hx : |x| ≤ t) (hy : |y| ≤ t ^ 2) :
    r + t / 2 ≤ r + 1 / (2 * r) * (x - y / 2) - 1 / (8 * r ^ 3) * x ^ 2 + 11 * t ^ 3 := by
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have hi1 : 1 / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hi3 : 1 / (8 * r ^ 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have ht0 : 0 < t := by linarith
  have ht2 : t ^ 2 ≤ 2 * t ^ 3 := by nlinarith [sq_nonneg t]
  have ht1 : t ≤ 4 * t ^ 3 := by nlinarith
  have b2 := abs_le.1 hx
  have b3 := abs_le.1 hy
  have g1 : -(1 / (2 * r) * (x - y / 2)) ≤ t + t ^ 2 / 2 := by
    calc _ = 1 / (2 * r) * (-(x - y / 2)) := by ring
      _ ≤ 1 / (2 * r) * (t + t ^ 2 / 2) := by gcongr; linarith
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hi1
  have g2 : 1 / (8 * r ^ 3) * x ^ 2 ≤ t ^ 2 := by
    calc _ ≤ 1 / (8 * r ^ 3) * t ^ 2 := by
          gcongr 1 / (8 * r ^ 3) * ?_; rw [← sq_abs]; gcongr
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hi3
  linarith

/-- **Lemma 2** of the written proof, with `L * √L` for `L ^ (3 / 2)` and the constant 11. -/
theorem lemma_two (z w : ℂ) (hz : 2 ≤ ‖z‖) :
    let ζ := w / z
    let L := 1 + Real.log ‖z‖
    U ‖z + w‖ ≤ U ‖z‖ + 1 / (2 * √L) * (ζ - ζ ^ 2 / 2).re - 1 / (8 * (L * √L)) * ζ.re ^ 2
      + 11 * ‖ζ‖ ^ 3 := by
  intro ζ L
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hz1 : 0 < ‖z‖ := by linarith
  have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by simp only [L]; linarith
  have hUz : U ‖z‖ = √L := U_eq (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = √L := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; exact hL
  have hr2 : 1 + Real.log ‖z‖ = r ^ 2 := by rw [hr, Real.sq_sqrt (by linarith)]
  rw [hUz, ← hr, show L = r ^ 2 from hr2, show r ^ 2 * r = r ^ 3 by ring]
  have hzw : ‖z + w‖ = ‖z‖ * ‖1 + ζ‖ := by
    rw [← norm_mul]; congr 1; simp only [ζ]; field_simp
  have hre : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
  have hsqre : |(ζ ^ 2).re| ≤ ‖ζ‖ ^ 2 := (Complex.abs_re_le_norm _).trans_eq (norm_pow _ _)
  have hre2 : (ζ - ζ ^ 2 / 2).re = ζ.re - (ζ ^ 2).re / 2 := by
    rw [Complex.sub_re]; congr 1
    rw [show (ζ ^ 2 / 2 : ℂ) = ζ ^ 2 / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  have ht0 : 0 ≤ ‖ζ‖ := norm_nonneg _
  clear_value ζ
  rw [hre2]
  rcases le_or_gt ‖ζ‖ (1 / 2) with h | h
  · have h1 := abs_log_sub_le (ζ := ζ) h
    rw [hre2] at h1
    have hn : 1 / 2 ≤ ‖1 + ζ‖ := by
      have := norm_sub_le (1 + ζ) ζ
      rw [add_sub_cancel_right, norm_one] at this
      linarith
    have hge : 1 ≤ ‖z + w‖ := by rw [hzw]; nlinarith
    have hlg : Real.log ‖z + w‖ = Real.log ‖z‖ + Real.log ‖1 + ζ‖ := by
      rw [hzw, Real.log_mul hz1.ne' (by linarith)]
    have hU : U ‖z + w‖ = √(r ^ 2 + Real.log ‖1 + ζ‖) := by
      rw [U_eq hge, hlg, ← hr2, ← add_assoc]
    have hnn : 0 ≤ r ^ 2 + Real.log ‖1 + ζ‖ := by
      have := Real.log_nonneg hge
      rw [hlg] at this
      rw [← hr2]; linarith
    rw [hU]
    exact (sqrt_add_le (by linarith) hnn).trans (near_ineq hr1 ht0 h hre hsqre h1)
  · refine le_trans ?_ (far_ineq hr1 h hre hsqre)
    have h1 : log⁺ ‖z + w‖ ≤ Real.log ‖z‖ + ‖ζ‖ := by
      have h2 : ‖1 + ζ‖ ≤ 1 + ‖ζ‖ := (norm_add_le _ _).trans (by rw [norm_one])
      calc _ ≤ log⁺ (‖z‖ * (1 + ‖ζ‖)) :=
            Real.posLog_le_posLog (by linarith [norm_nonneg (z + w)]) (by rw [hzw]; gcongr)
        _ = Real.log (‖z‖ * (1 + ‖ζ‖)) := Real.posLog_eq_log (by
            rw [abs_of_nonneg (by positivity)]; nlinarith)
        _ = Real.log ‖z‖ + Real.log (1 + ‖ζ‖) := Real.log_mul (by positivity) (by positivity)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ‖ζ‖)]
    rw [U, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith

/-! ### The mean value inequality -/

lemma re_sq_eq (ζ : ℂ) : ζ.re ^ 2 = (‖ζ‖ ^ 2 + (ζ ^ 2).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two ζ, Complex.mul_re]; ring

/-- Lemma 2 for `z / M` and `w / M`, in a form that is linear in the moments of `w`. -/
lemma U_linear (z : ℂ) {M p : ℝ} (hM : 1 ≤ M) (hz : 2 * M ≤ ‖z‖) (hp : 0 < p) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 / 2 ∧ b = 1 / (8 * U (‖z‖ / M) ^ 3) ∧ ∀ w : ℂ,
    U (‖z + w‖ / M) ≤ U (‖z‖ / M) + (a * (w / z).re - (a + b) / 2 * ((w / z) ^ 2).re
      - b / 2 * ‖w / z‖ ^ 2) + 11 / 2 * (‖w / z‖ ^ 2 / p + p * ‖w / z‖ ^ 4) := by
  have hM0 : 0 < M := by linarith
  have hzM : 2 ≤ ‖z / (M : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0, le_div_iff₀ hM0]; exact hz
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have e3 : ‖z / (M : ℂ)‖ = ‖z‖ / M := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0]
  have hR := one_le_U (‖z‖ / M)
  refine ⟨1 / (2 * U (‖z‖ / M)), 1 / (8 * U (‖z‖ / M) ^ 3), by positivity, ?_, rfl, fun w => ?_⟩
  · gcongr; linarith
  have h := lemma_two (z / M) (w / M) hzM
  have e1 : w / M / (z / M) = w / z := by field_simp
  have e2 : ‖z / (M : ℂ) + w / M‖ = ‖z + w‖ / M := by
    rw [← add_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0]
  simp only [e1, e2, e3] at h
  rw [e3] at hzM
  have hU : √(1 + Real.log (‖z‖ / M)) = U (‖z‖ / M) := (U_eq (by linarith)).symm
  have hL : 1 + Real.log (‖z‖ / M) = U (‖z‖ / M) ^ 2 := by
    rw [← hU, Real.sq_sqrt]
    have := Real.log_nonneg (by linarith : 1 ≤ ‖z‖ / M)
    linarith
  rw [hU, hL] at h
  refine h.trans ?_
  set ζ := w / z
  have h3 : ‖ζ‖ ^ 3 ≤ (‖ζ‖ ^ 2 / p + p * ‖ζ‖ ^ 4) / 2 := by
    have : 0 ≤ ‖ζ‖ ^ 2 / p * (1 - p * ‖ζ‖) ^ 2 := by positivity
    have e : ‖ζ‖ ^ 2 / p * (1 - p * ‖ζ‖) ^ 2 = ‖ζ‖ ^ 2 / p + p * ‖ζ‖ ^ 4 - 2 * ‖ζ‖ ^ 3 := by
      field_simp; ring
    linarith
  have hre2 : (ζ - ζ ^ 2 / 2).re = ζ.re - (ζ ^ 2).re / 2 := by
    rw [Complex.sub_re]; congr 1
    rw [show (ζ ^ 2 / 2 : ℂ) = ζ ^ 2 / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  rw [hre2, re_sq_eq, show U (‖z‖ / M) ^ 2 * U (‖z‖ / M) = U (‖z‖ / M) ^ 3 by ring]
  linarith

lemma exists_large (K : ℝ) : ∃ p₀ : ℝ, 2 ≤ p₀ ∧ ∀ p, p₀ ≤ p → K * U (p ^ 4) ^ 3 ≤ p := by
  have h1 : (fun x : ℝ => (1 + 4 * Real.log x) ^ 2) =o[atTop] (id : ℝ → ℝ) := by
    have e : (fun x : ℝ => (1 + 4 * Real.log x) ^ 2)
        = fun x => 1 + (8 * Real.log x + 16 * Real.log x ^ 2) := by ext x; ring
    rw [e]
    refine (Asymptotics.isLittleO_const_id_atTop 1).add
      ((Real.isLittleO_log_id_atTop.const_mul_left 8).add
        (isLittleO_pow_log_id_atTop.const_mul_left 16))
  have h2 := h1.bound (show 0 < (|K| + 1)⁻¹ by positivity)
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 h2
  refine ⟨max 2 p₁, le_max_left _ _, fun p hp => ?_⟩
  have h3 := hp₁ p ((le_max_right _ _).trans hp)
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hlog := Real.log_nonneg (by linarith : 1 ≤ p)
  have hU : U (p ^ 4) = √(1 + 4 * Real.log p) := by
    rw [U_eq (one_le_pow₀ (by linarith)), Real.log_pow]; norm_num
  have hU1 := one_le_U (p ^ 4)
  have hU4 : U (p ^ 4) ^ 3 ≤ (1 + 4 * Real.log p) ^ 2 := by
    calc _ ≤ U (p ^ 4) ^ 4 := pow_le_pow_right₀ hU1 (by norm_num)
      _ = (U (p ^ 4) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hU, Real.sq_sqrt (by linarith)]
  simp only [id, Real.norm_eq_abs] at h3
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 + 4 * Real.log p) ^ 2),
    abs_of_nonneg (by linarith : 0 ≤ p), inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
  have h5 : 0 ≤ U (p ^ 4) ^ 3 := by positivity
  nlinarith [le_abs_self K, mul_le_mul_of_nonneg_right (le_abs_self K) h5, abs_nonneg K]

/-- The mean of `U` does not increase. This is the estimate (6) of the written proof with its two
consequences, in terms of bounds for the moments of the perturbation `w`. -/
lemma mean_U_le (K : ℝ) (hK : 1 ≤ K) : ∃ p₀ : ℝ, 2 ≤ p₀ ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℂ) (w : ℝ → ℂ) (B M T p : ℝ),
    Continuous w → (∀ t, ‖w t‖ ≤ B) → p₀ ≤ p → ‖z‖ = p ^ 4 → 0 ≤ T →
    ‖∫ t, w t ∂ν‖ ≤ K → ‖∫ t, w t ^ 2 ∂ν‖ ≤ K * p ^ 3 → T - K * p ^ 3 ≤ ∫ t, ‖w t‖ ^ 2 ∂ν →
    ∫ t, ‖w t‖ ^ 2 ∂ν ≤ K * p ^ 6 → ∫ t, ‖w t‖ ^ 4 ∂ν ≤ K * p ^ 12 →
    1 ≤ M → M ≤ 2 → (T = p ^ 6 ∨ M = 2) → ∫ t, U (‖z + w t‖ / M) ∂ν ≤ U ‖z‖ := by
  obtain ⟨p₀, hp₀, hlarge⟩ := exists_large (224 * K)
  refine ⟨p₀, hp₀, ?_⟩
  intro ν _ z w B M T p hw hB hp hz hT m1 m2 m3 m3' m4 hM1 hM2 hcase
  have hp2 : 2 ≤ p := hp₀.trans hp
  have hp0 : 0 < p := by linarith
  have hr := hlarge p hp
  rw [← hz] at hr
  have hr1 := one_le_U ‖z‖
  have hz16 : 16 ≤ ‖z‖ := by
    rw [hz]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ p ^ 4 := by gcongr
  have hzpos : 0 < ‖z‖ := by linarith
  have hz2 : 2 * M ≤ ‖z‖ := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have bdd : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E) (C : ℝ), Continuous g →
      (∀ t, ‖g t‖ ≤ C) → Integrable g ν := fun g C hg h =>
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall h)
  have i1 : Integrable w ν := bdd w B hw hB
  have i2 : Integrable (fun t => w t ^ 2) ν := bdd _ (B ^ 2) (by fun_prop) fun t => by
    rw [norm_pow]; gcongr; exact hB t
  have i3 : Integrable (fun t => ‖w t‖ ^ 2) ν := bdd _ (B ^ 2) (by fun_prop) fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr; exact hB t
  have i4 : Integrable (fun t => ‖w t‖ ^ 4) ν := bdd _ (B ^ 4) (by fun_prop) fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr; exact hB t
  obtain ⟨a, b, ha0, ha1, hb, hlin⟩ := U_linear z hM1 hz2 hp0
  set R := U (‖z‖ / M) with hR
  have hR1 : 1 ≤ R := one_le_U _
  have hRr : R ≤ U ‖z‖ := U_mono (by positivity) (div_le_self hzpos.le hM1)
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hb1 : b ≤ 1 / 8 := by
    rw [hb]; gcongr; linarith [one_le_pow₀ (n := 3) hR1]
  -- the moments of `w / z`
  have n1 : ∫ t, (w t / z).re ∂ν ≤ K / p ^ 4 := by
    have e : ∫ t, (w t / z).re ∂ν = ((∫ t, w t ∂ν) / z).re := by
      rw [← integral_div]; exact integral_re (i1.div_const z)
    rw [e]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, hz]; gcongr
  have n2 : -(K / p ^ 5) ≤ ∫ t, ((w t / z) ^ 2).re ∂ν := by
    have e : ∫ t, ((w t / z) ^ 2).re ∂ν = ((∫ t, w t ^ 2 ∂ν) / z ^ 2).re := by
      rw [← integral_div]
      simp only [div_pow]
      exact integral_re (i2.div_const (z ^ 2))
    rw [e]
    refine le_trans ?_ (abs_le.1 (Complex.abs_re_le_norm _)).1
    rw [neg_le_neg_iff, norm_div, norm_pow, hz]
    calc _ ≤ K * p ^ 3 / (p ^ 4) ^ 2 := by gcongr
      _ = _ := by field_simp
  have e3 : ∀ t, ‖w t / z‖ ^ 2 = ‖w t‖ ^ 2 / p ^ 8 := fun t => by
    rw [norm_div, hz, div_pow]; ring
  have e4 : ∀ t, ‖w t / z‖ ^ 4 = ‖w t‖ ^ 4 / p ^ 16 := fun t => by
    rw [norm_div, hz, div_pow]; ring
  have n3 : T / p ^ 8 - K / p ^ 5 ≤ ∫ t, ‖w t / z‖ ^ 2 ∂ν := by
    simp only [e3]
    rw [integral_div]
    calc _ = (T - K * p ^ 3) / p ^ 8 := by field_simp
      _ ≤ _ := by gcongr
  have n3' : ∫ t, ‖w t / z‖ ^ 2 ∂ν ≤ K / p ^ 2 := by
    simp only [e3]
    rw [integral_div]
    calc _ ≤ K * p ^ 6 / p ^ 8 := by gcongr
      _ = _ := by field_simp
  have n4 : ∫ t, ‖w t / z‖ ^ 4 ∂ν ≤ K / p ^ 4 := by
    simp only [e4]
    rw [integral_div]
    calc _ ≤ K * p ^ 12 / p ^ 16 := by gcongr
      _ = _ := by field_simp
  have j1 : Integrable (fun t => (w t / z).re) ν := (i1.div_const z).re
  have j2 : Integrable (fun t => ((w t / z) ^ 2).re) ν := by
    simp only [div_pow]; exact (i2.div_const (z ^ 2)).re
  have j3 : Integrable (fun t => ‖w t / z‖ ^ 2) ν := by simp only [e3]; exact i3.div_const _
  have j4 : Integrable (fun t => ‖w t / z‖ ^ 4) ν := by simp only [e4]; exact i4.div_const _
  -- integrate the linear bound
  have k1 : Integrable (fun t => a * (w t / z).re - (a + b) / 2 * ((w t / z) ^ 2).re) ν :=
    (j1.const_mul a).sub (j2.const_mul _)
  have k2 : Integrable (fun t => a * (w t / z).re - (a + b) / 2 * ((w t / z) ^ 2).re
      - b / 2 * ‖w t / z‖ ^ 2) ν := k1.sub (j3.const_mul _)
  have k3 : Integrable (fun t => ‖w t / z‖ ^ 2 / p + p * ‖w t / z‖ ^ 4) ν :=
    (j3.div_const p).add (j4.const_mul p)
  have k4 : Integrable (fun t => R + (a * (w t / z).re - (a + b) / 2 * ((w t / z) ^ 2).re
      - b / 2 * ‖w t / z‖ ^ 2)) ν := (integrable_const R).add k2
  have k0 : Integrable (fun t => U (‖z + w t‖ / M)) ν := by
    refine bdd _ (U (‖z‖ + B)) (continuous_U.comp (by fun_prop)) fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [one_le_U (‖z + w t‖ / M)])]
    refine U_mono (by positivity) ((div_le_self (norm_nonneg _) hM1).trans ?_)
    exact (norm_add_le _ _).trans (by gcongr; exact hB t)
  have main : ∫ t, U (‖z + w t‖ / M) ∂ν ≤ R + (a * ∫ t, (w t / z).re ∂ν
      - (a + b) / 2 * ∫ t, ((w t / z) ^ 2).re ∂ν - b / 2 * ∫ t, ‖w t / z‖ ^ 2 ∂ν)
      + 11 / 2 * ((∫ t, ‖w t / z‖ ^ 2 ∂ν) / p + p * ∫ t, ‖w t / z‖ ^ 4 ∂ν) := by
    refine (integral_mono k0 (k4.add (k3.const_mul (11 / 2))) fun t => hlin (w t)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add k4 (k3.const_mul _), integral_add (integrable_const R) k2,
      integral_sub k1 (j3.const_mul _), integral_sub (j1.const_mul a) (j2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (j3.div_const p) (j4.const_mul p), integral_div, integral_const_mul]
    simp
  -- collect the errors
  have hKp : 0 ≤ K / p ^ 3 := by positivity
  have q4 : K / p ^ 4 ≤ K / p ^ 3 := by
    gcongr
    · linarith
    · norm_num
  have q5 : K / p ^ 5 ≤ K / p ^ 3 := by
    gcongr
    · linarith
    · norm_num
  have q50 : 0 ≤ K / p ^ 5 := by positivity
  have q40 : 0 ≤ K / p ^ 4 := by positivity
  have l1 : a * ∫ t, (w t / z).re ∂ν ≤ K / p ^ 3 :=
    calc _ ≤ a * (K / p ^ 4) := by gcongr
      _ ≤ 1 * (K / p ^ 3) := by gcongr; linarith
      _ = _ := one_mul _
  have l2 : -((a + b) / 2 * ∫ t, ((w t / z) ^ 2).re ∂ν) ≤ K / p ^ 3 :=
    calc _ = (a + b) / 2 * -∫ t, ((w t / z) ^ 2).re ∂ν := by ring
      _ ≤ (a + b) / 2 * (K / p ^ 5) := by gcongr; linarith
      _ ≤ 1 * (K / p ^ 3) := by gcongr; linarith
      _ = _ := one_mul _
  have l3 : -(b / 2 * ∫ t, ‖w t / z‖ ^ 2 ∂ν) ≤ K / p ^ 3 - b / 2 * (T / p ^ 8) :=
    calc _ ≤ -(b / 2 * (T / p ^ 8 - K / p ^ 5)) := by gcongr
      _ = b / 2 * (K / p ^ 5) - b / 2 * (T / p ^ 8) := by ring
      _ ≤ 1 * (K / p ^ 3) - b / 2 * (T / p ^ 8) := by gcongr; linarith
      _ = _ := by rw [one_mul]
  have l4 : (∫ t, ‖w t / z‖ ^ 2 ∂ν) / p ≤ K / p ^ 3 :=
    calc _ ≤ K / p ^ 2 / p := by gcongr
      _ = _ := by field_simp
  have l5 : p * ∫ t, ‖w t / z‖ ^ 4 ∂ν ≤ K / p ^ 3 :=
    calc _ ≤ p * (K / p ^ 4) := by gcongr
      _ = _ := by field_simp
  have total : ∫ t, U (‖z + w t‖ / M) ∂ν ≤ R + 14 * (K / p ^ 3) - b / 2 * (T / p ^ 8) := by
    linarith
  have hbT : 0 ≤ b / 2 * (T / p ^ 8) := by positivity
  have hr3 : 1 ≤ U ‖z‖ ^ 3 := one_le_pow₀ hr1
  rcases hcase with rfl | rfl
  · -- the variance term dominates
    have h1 : 14 * (K / p ^ 3) ≤ b / 2 * (p ^ 6 / p ^ 8) := by
      have h2 : 1 / (8 * U ‖z‖ ^ 3) ≤ b := by rw [hb]; gcongr
      have h3 : b / 2 * (p ^ 6 / p ^ 8) = b / 2 / p ^ 2 := by field_simp
      rw [h3]
      refine le_trans ?_ (show 1 / (8 * U ‖z‖ ^ 3) / 2 / p ^ 2 ≤ b / 2 / p ^ 2 by gcongr)
      rw [div_div, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : p ^ 2 * (224 * K * U ‖z‖ ^ 3) ≤ p ^ 2 * p := by gcongr
      linarith
    linarith
  · -- the largest term has doubled
    have h1 : R ≤ U ‖z‖ - 1 / (4 * U ‖z‖) := by
      have h2 : R ^ 2 = U ‖z‖ ^ 2 - Real.log 2 := by
        rw [hR, U_eq (by linarith), U_eq (by linarith), Real.sq_sqrt, Real.sq_sqrt,
          Real.log_div (by linarith) two_ne_zero]
        · ring
        · linarith [Real.log_nonneg (by linarith : 1 ≤ ‖z‖)]
        · linarith [Real.log_nonneg (by linarith : 1 ≤ ‖z‖ / 2)]
      have h3 : 1 / (4 * U ‖z‖) ≤ 1 / 4 := by gcongr; linarith
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      have h4 : (U ‖z‖ - 1 / (4 * U ‖z‖)) ^ 2
          = U ‖z‖ ^ 2 - 1 / 2 + (1 / (4 * U ‖z‖)) ^ 2 := by field_simp; ring
      rw [h2, h4]
      have h5 := Real.one_sub_inv_le_log_of_pos two_pos
      norm_num at h5
      linarith [sq_nonneg (1 / (4 * U ‖z‖))]
    have h2 : 14 * (K / p ^ 3) ≤ 1 / (4 * U ‖z‖) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : U ‖z‖ ≤ U ‖z‖ ^ 3 := le_self_pow₀ hr1 (by norm_num)
      have h6 : p ≤ p ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have h7 : 224 * K * U ‖z‖ ≤ 224 * K * U ‖z‖ ^ 3 := by gcongr
      have h8 : 0 ≤ K * U ‖z‖ := by positivity
      linarith
    linarith

/-- The mean value inequality for one step: `φ` is `z + h` up to a bounded error, the moments of `h`
are those of a lacunary sum with variance `T ≤ |z| ^ (3 / 2)`, and either the variance is equal to
this bound or the largest term doubles. -/
theorem step_mean (A : ℝ) (hA : 1 ≤ A) : ∃ s₀ : ℝ, 8 ≤ s₀ ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℂ) (φ h : ℝ → ℂ) (B M T : ℝ),
    Continuous φ → Continuous h → (∀ t, ‖φ t‖ ≤ B) → (∀ t, ‖h t‖ ≤ B) → s₀ ≤ ‖z‖ →
    (∀ᵐ t ∂ν, ‖φ t - z - h t‖ ≤ A) → ‖∫ t, h t ∂ν‖ ≤ A → ‖∫ t, h t ^ 2 ∂ν‖ ≤ A →
    |∫ t, ‖h t‖ ^ 2 ∂ν - T| ≤ A → ∫ t, ‖h t‖ ^ 4 ∂ν ≤ A * T ^ 2 → 0 ≤ T → T ≤ √‖z‖ ^ 3 →
    1 ≤ M → M ≤ 2 → (T = √‖z‖ ^ 3 ∨ M = 2) → ∫ t, U (‖φ t‖ / M) ∂ν ≤ U ‖z‖ := by
  obtain ⟨p₀, hp₀, hmain⟩ := mean_U_le (16 * A ^ 4) (by nlinarith [one_le_pow₀ (n := 4) hA])
  refine ⟨max 8 (p₀ ^ 4), le_max_left _ _, ?_⟩
  intro ν _ z φ h B M T hφ hh hφB hhB hz he m1 m2 m3 m4 hT0 hT hM1 hM2 hcase
  obtain ⟨p, hp⟩ : ∃ p, p = √√‖z‖ := ⟨_, rfl⟩
  have hp2 : p ^ 2 = √‖z‖ := by rw [hp, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hp4 : ‖z‖ = p ^ 4 := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp2, Real.sq_sqrt (norm_nonneg _)]
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hpp : p₀ ≤ p := by
    have : p₀ ^ 4 ≤ p ^ 4 := by rw [← hp4]; exact (le_max_right _ _).trans hz
    exact le_of_pow_le_pow_left₀ (by norm_num) hp0 this
  have hp1 : 1 ≤ p := by linarith
  have h6 : √‖z‖ ^ 3 = p ^ 6 := by rw [← hp2]; ring
  rw [h6] at hT hcase
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hhB 0)
  have hA0 : 0 < A := by linarith
  let w : ℝ → ℂ := fun t => φ t - z
  have hw : Continuous w := by fun_prop
  have hwB : ∀ t, ‖w t‖ ≤ B + ‖z‖ := fun t => (norm_sub_le _ _).trans (by gcongr; exact hφB t)
  have bdd : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E) (C : ℝ), Continuous g →
      (∀ t, ‖g t‖ ≤ C) → Integrable g ν := fun g C hg h =>
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall h)
  have pw : ∀ {g : ℝ → ℂ} {C : ℝ}, (∀ t, ‖g t‖ ≤ C) → ∀ (k : ℕ) t, ‖‖g t‖ ^ k‖ ≤ C ^ k := by
    intro g C hg k t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr; exact hg t
  have ih1 : Integrable h ν := bdd h B hh hhB
  have ih2 : Integrable (fun t => h t ^ 2) ν := bdd _ (B ^ 2) (by fun_prop) fun t => by
    rw [norm_pow]; gcongr; exact hhB t
  have iw1 : Integrable w ν := bdd w _ hw hwB
  have iw2 : Integrable (fun t => w t ^ 2) ν := bdd _ ((B + ‖z‖) ^ 2) (by fun_prop) fun t => by
    rw [norm_pow]; gcongr; exact hwB t
  have ihn : Integrable (fun t => ‖h t‖) ν := ih1.norm
  have ih3 : Integrable (fun t => ‖h t‖ ^ 2) ν := bdd _ _ (by fun_prop) (pw hhB 2)
  have ih4 : Integrable (fun t => ‖h t‖ ^ 4) ν := bdd _ _ (by fun_prop) (pw hhB 4)
  have iw3 : Integrable (fun t => ‖w t‖ ^ 2) ν := bdd _ _ (by fun_prop) (pw hwB 2)
  have iw4 : Integrable (fun t => ‖w t‖ ^ 4) ν := bdd _ _ (by fun_prop) (pw hwB 4)
  have hq1 : 1 ≤ p ^ 3 := one_le_pow₀ hp1
  have hq6 : 1 ≤ p ^ 6 := one_le_pow₀ hp1
  have hq12 : 1 ≤ p ^ 12 := one_le_pow₀ hp1
  have hA2 : A ≤ A ^ 4 := le_self_pow₀ hA (by norm_num)
  have hA24 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ hA (by norm_num)
  have hA12 : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have b3 := abs_le.1 m3
  have up1 : ∀ x : ℝ, 1 ≤ x → A ≤ A ^ 4 * x := fun x hx =>
    hA2.trans (le_mul_of_one_le_right (by positivity) hx)
  have up2 : ∀ x : ℝ, 1 ≤ x → A ^ 2 ≤ A ^ 4 * x := fun x hx =>
    hA24.trans (le_mul_of_one_le_right (by positivity) hx)
  have hle : ∀ᵐ t ∂ν, ‖w t‖ ≤ ‖h t‖ + A := by
    filter_upwards [he] with t ht
    have : w t = h t + (φ t - z - h t) := by simp only [w]; ring
    calc _ = ‖h t + (φ t - z - h t)‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  -- the first absolute moment of `h`
  have a1 : ∫ t, ‖h t‖ ∂ν ≤ 2 * A * p ^ 3 := by
    have pt : ∀ t, ‖h t‖ ≤ ‖h t‖ ^ 2 * (1 / (2 * p ^ 3)) + p ^ 3 / 2 := fun t => by
      have : 0 ≤ (‖h t‖ - p ^ 3) ^ 2 * (1 / (2 * p ^ 3)) := by positivity
      have e : (‖h t‖ - p ^ 3) ^ 2 * (1 / (2 * p ^ 3))
          = ‖h t‖ ^ 2 * (1 / (2 * p ^ 3)) + p ^ 3 / 2 - ‖h t‖ := by field_simp; ring
      linarith
    calc _ ≤ ∫ t, (‖h t‖ ^ 2 * (1 / (2 * p ^ 3)) + p ^ 3 / 2) ∂ν :=
          integral_mono ihn ((ih3.mul_const _).add (integrable_const _)) pt
      _ = (∫ t, ‖h t‖ ^ 2 ∂ν) * (1 / (2 * p ^ 3)) + p ^ 3 / 2 := by
          rw [integral_add (ih3.mul_const _) (integrable_const _), integral_mul_const]; simp
      _ ≤ (p ^ 6 + A * p ^ 6) * (1 / (2 * p ^ 3)) + p ^ 3 / 2 := by
          gcongr; linarith [le_mul_of_one_le_right hA0.le hq6]
      _ = (1 + A / 2) * p ^ 3 := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  have key := hmain ν z w (B + ‖z‖) M T p hw hwB hpp hp4 hT0 ?_ ?_ ?_ ?_ ?_ hM1 hM2 hcase
  · simpa [w] using key
  · -- the mean
    have e : ∫ t, w t ∂ν = ∫ t, (w t - h t) ∂ν + ∫ t, h t ∂ν := by
      rw [integral_sub iw1 ih1]; ring
    have h1 : ‖∫ t, (w t - h t) ∂ν‖ ≤ A := by
      simpa using norm_integral_le_of_norm_le_const (μ := ν) he
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · -- the mean of the square
    have e : ∫ t, w t ^ 2 ∂ν = ∫ t, (w t ^ 2 - h t ^ 2) ∂ν + ∫ t, h t ^ 2 ∂ν := by
      rw [integral_sub iw2 ih2]; ring
    have h1 : ‖∫ t, (w t ^ 2 - h t ^ 2) ∂ν‖ ≤ ∫ t, (A * (2 * ‖h t‖ + A)) ∂ν := by
      refine norm_integral_le_of_norm_le
        (((ihn.const_mul 2).add (integrable_const A)).const_mul A) ?_
      filter_upwards [he] with t ht
      rw [show w t ^ 2 - h t ^ 2 = (φ t - z - h t) * (2 * h t + (φ t - z - h t)) by
        simp only [w]; ring, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_two]; gcongr
    rw [integral_const_mul, integral_add (ihn.const_mul 2) (integrable_const A),
      integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 : A * (2 * ∫ t, ‖h t‖ ∂ν + A) ≤ A * (2 * (2 * A * p ^ 3) + A) := by gcongr
    have h3 := up2 _ hq1
    have h4 := up1 _ hq1
    have h5 : A ^ 2 * p ^ 3 ≤ A ^ 4 * p ^ 3 := by gcongr
    have h6 : A * (2 * (2 * A * p ^ 3) + A) = 4 * (A ^ 2 * p ^ 3) + A ^ 2 := by ring
    linarith
  · -- the lower bound for the variance
    have h1 : ∫ t, (‖h t‖ ^ 2 - 2 * A * ‖h t‖) ∂ν ≤ ∫ t, ‖w t‖ ^ 2 ∂ν := by
      refine integral_mono_ae (ih3.sub (ihn.const_mul _)) iw3 ?_
      filter_upwards [he] with t ht
      have h2 : ‖h t‖ ≤ ‖w t‖ + A := by
        have : h t = w t - (φ t - z - h t) := by simp only [w]; ring
        calc _ = ‖w t - (φ t - z - h t)‖ := by rw [← this]
          _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
      have h3 := norm_nonneg (h t)
      have h4 := norm_nonneg (w t)
      rcases le_total ‖h t‖ A with h5 | h5
      · nlinarith
      · nlinarith [mul_self_le_mul_self (sub_nonneg.2 h5) (by linarith : ‖h t‖ - A ≤ ‖w t‖)]
    rw [integral_sub ih3 (ihn.const_mul _), integral_const_mul] at h1
    refine le_trans ?_ h1
    have h2 : 2 * A * ∫ t, ‖h t‖ ∂ν ≤ 2 * A * (2 * A * p ^ 3) := by gcongr
    have h4 := up1 _ hq1
    have h5 : A ^ 2 * p ^ 3 ≤ A ^ 4 * p ^ 3 := by gcongr
    have h6 : 2 * A * (2 * A * p ^ 3) = 4 * (A ^ 2 * p ^ 3) := by ring
    linarith
  · -- the upper bound for the variance
    have h1 : ∫ t, ‖w t‖ ^ 2 ∂ν ≤ ∫ t, (2 * ‖h t‖ ^ 2 + 2 * A ^ 2) ∂ν := by
      refine integral_mono_ae iw3 ((ih3.const_mul 2).add (integrable_const _)) ?_
      filter_upwards [hle] with t h2
      calc _ ≤ (‖h t‖ + A) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖h t‖ - A)]
    rw [integral_add (ih3.const_mul 2) (integrable_const _), integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    have h4 := up1 _ hq6
    have h5 := up2 _ hq6
    have h6 : p ^ 6 ≤ A ^ 4 * p ^ 6 := le_mul_of_one_le_left (by positivity) hA12
    linarith
  · -- the fourth moment
    have h1 : ∫ t, ‖w t‖ ^ 4 ∂ν ≤ ∫ t, (8 * ‖h t‖ ^ 4 + 8 * A ^ 4) ∂ν := by
      refine integral_mono_ae iw4 ((ih4.const_mul 8).add (integrable_const _)) ?_
      filter_upwards [hle] with t h2
      have h3 := add_pow_le (norm_nonneg (h t)) hA0.le 4
      norm_num at h3
      calc _ ≤ (‖h t‖ + A) ^ 4 := by gcongr
        _ ≤ _ := by linarith
    rw [integral_add (ih4.const_mul 8) (integrable_const _), integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    have h4 : A * T ^ 2 ≤ A ^ 4 * p ^ 12 := by
      calc _ ≤ A ^ 4 * (p ^ 6) ^ 2 := by gcongr
        _ = _ := by ring
    have h5 : A ^ 4 ≤ A ^ 4 * p ^ 12 := le_mul_of_one_le_right (by positivity) hq12
    linarith

end HadamardGapLowerGrowth
