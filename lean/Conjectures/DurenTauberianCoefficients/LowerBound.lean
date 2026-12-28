import Conjectures.DurenTauberianCoefficients.Example
import Conjectures.DurenTauberianCoefficients.Sharp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The two sides of the contradiction in Theorem 2

A coefficient estimate with an extra factor `(log n)^(-3)` would make `f - λk` too small at the
peaks of the waves. This file has the upper bound for `f - λk` and the position of the peaks.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ} {lam : ℂ} {σ : ℝ}

/-- The comparison (10) of the proof. -/
theorem abel_bound (hf : IsS f) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hO : (fun n : ℕ => coef f n / n - lam) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-σ) / Real.log n ^ 3) :
    ∃ K X₀ : ℝ, 0 ≤ K ∧ ∀ X : ℝ, X₀ ≤ X → ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / X →
      ‖f z - lam * koebe z‖ ≤ K * (X ^ (2 - σ) / Real.log X ^ 3) := by
  obtain ⟨c, hc, hb⟩ := hO.exists_pos
  rw [Asymptotics.IsBigOWith, eventually_atTop] at hb
  obtain ⟨n₀, hb⟩ := hb
  set B := 1 + ‖lam‖ with hB
  have hB0 : 0 < B := by positivity
  have hlogo : ∀ᶠ X : ℝ in atTop, Real.log X ^ 3 ≤ X ^ (1 / 4 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound one_pos
    filter_upwards [h, eventually_ge_atTop 1] with X h1 h2
    have hX : 0 ≤ X := by linarith
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h2),
      Real.norm_of_nonneg (Real.rpow_nonneg hX _)] at h1
    calc _ ≤ (X ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ (Real.log_nonneg h2) h1 3
      _ = _ := by rw [← Real.rpow_mul_natCast hX]; norm_num
  have hbig : ∀ᶠ X : ℝ in atTop, max (n₀ : ℝ) 2 ≤ X ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop _
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hlogo.and (hbig.and (eventually_ge_atTop (2 : ℝ))))
  refine ⟨2 * (B + 64 * c), X₀, by positivity, fun X hX z hz => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hX₀ X hX
  have hXp : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set M := X ^ (1 - σ) / Real.log X ^ 3 with hM
  have hM0 : 0 < M := by positivity
  have hpt : ∀ n : ℕ, ‖coef f n - lam * n‖ ≤ (B + 64 * c) * M * (1 + n / X) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnX : 0 ≤ (n : ℝ) / X := by positivity
    rcases le_or_gt (n : ℝ) (X ^ (1 / 4 : ℝ)) with h | h
    · have a1 : ‖coef f n - lam * n‖ ≤ B * n := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        have := hf.norm_coef_le n
        rw [hB]; linarith
      have a2 : X ^ (1 / 4 : ℝ) ≤ M := by
        rw [hM, le_div_iff₀ (by positivity)]
        calc _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by gcongr
          _ = X ^ (1 / 4 + 1 / 4 : ℝ) := (Real.rpow_add hXp _ _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc _ ≤ B * M := a1.trans (mul_le_mul_of_nonneg_left (h.trans a2) hB0.le)
        _ ≤ (B + 64 * c) * M * 1 := by nlinarith [mul_pos hc hM0]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hn2 : 2 < (n : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans g2) h
      have hnn : n₀ ≤ n := by
        exact_mod_cast ((le_max_left _ _).trans g2).trans h.le
      have hn0 : 0 < (n : ℝ) := by linarith
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      have hln : 0 < Real.log n := Real.log_pos (by linarith)
      have a1 := hb n hnn
      rw [show coef f n / n - lam = (coef f n - lam * n) / n by field_simp, norm_div,
        Complex.norm_natCast, div_le_iff₀ hn0, Real.norm_of_nonneg (by positivity)] at a1
      have a2 : Real.log X / 4 ≤ Real.log n := by
        have := Real.log_le_log (by positivity) h.le
        rw [Real.log_rpow hXp] at this
        linarith
      have a3 : (n : ℝ) ^ (-σ) * n ≤ X ^ (1 - σ) * (1 + n / X) := by
        rw [← Real.rpow_add_one hn0.ne']
        rcases le_total (n : ℝ) X with h4 | h4
        · calc _ ≤ X ^ (-σ + 1) * 1 := by
                rw [mul_one]; exact Real.rpow_le_rpow hn0.le h4 (by linarith)
            _ ≤ _ := by
                rw [neg_add_eq_sub]
                exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · have h5 : (n : ℝ) ^ (-σ) ≤ X ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos hXp h4 (by linarith)
          have h6 : X ^ (1 - σ) = X ^ (-σ) * X := by
            rw [← Real.rpow_add_one hXp.ne', neg_add_eq_sub]
          rw [Real.rpow_add_one hn0.ne', h6]
          calc _ ≤ X ^ (-σ) * n := mul_le_mul_of_nonneg_right h5 hn0.le
            _ = X ^ (-σ) * X * (n / X) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a4 : (Real.log X / 4) ^ 3 ≤ Real.log n ^ 3 := pow_le_pow_left₀ (by positivity) a2 3
      calc _ ≤ c * ((n : ℝ) ^ (-σ) / Real.log n ^ 3) * n := a1
        _ = c * ((n : ℝ) ^ (-σ) * n / Real.log n ^ 3) := by ring
        _ ≤ c * (X ^ (1 - σ) * (1 + n / X) / (Real.log X / 4) ^ 3) := by gcongr
        _ = 64 * c * M * (1 + n / X) := by rw [hM]; field_simp; norm_num
        _ ≤ _ := by gcongr; linarith
  -- summation
  set ρ := 1 - 1 / X with hρ
  have hX1 : 0 < 1 / X := by positivity
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans hz
  have hρ1 : ρ < 1 := by linarith
  have hρn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have s1 := (hasSum_geometric_of_norm_lt_one hρn)
  have s2 := (hasSum_coe_mul_geometric_of_norm_lt_one hρn)
  have s3 := (s1.add (s2.mul_right (1 / X))).mul_left ((B + 64 * c) * M)
  have s4 := (ser_coef hf.hol z hzb).sub ((ser_koebe z hzb).mul_left lam)
  have hle := s4.norm_le_of_bounded s3 (fun n => by
    have e : coef f n * z ^ n - lam * (n * z ^ n) = (coef f n - lam * n) * z ^ n := by ring
    rw [e, norm_mul, norm_pow]
    calc _ ≤ (B + 64 * c) * M * (1 + n / X) * ρ ^ n :=
          mul_le_mul (hpt n) (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity)
            (by positivity)
      _ = _ := by ring)
  refine hle.trans ?_
  have e1 : (1 - ρ)⁻¹ = X := by rw [hρ, sub_sub_cancel, one_div, inv_inv]
  have e2 : ρ / (1 - ρ) ^ 2 * (1 / X) ≤ X := by
    rw [hρ, sub_sub_cancel]
    have : (1 - 1 / X) / (1 / X) ^ 2 * (1 / X) = X - 1 := by field_simp
    rw [this]; linarith
  rw [e1]
  have e3 : X ^ (2 - σ) = X ^ (1 - σ) * X := by
    rw [← Real.rpow_add_one hXp.ne']; congr 1; ring
  calc _ ≤ (B + 64 * c) * M * (X + X) := by gcongr
    _ = _ := by rw [hM, e3]; ring

/-- The point of the disc that belongs to a peak. -/
def peakPoint (N l : ℕ) : ℂ := 1 - 1 / peak N l

private theorem peak_ne (N l : ℕ) : peak N l ≠ 0 := by
  have := peak_re_pos N l
  rintro h
  rw [h] at this
  simp at this

theorem peakPoint_inv (N l : ℕ) : 1 / (1 - peakPoint N l) = peak N l := by
  rw [peakPoint, sub_sub_cancel, one_div_one_div]

/-- The peak points lie at the distance at least `1/(4 κ_l Y_l)` from the circle. -/
theorem norm_peakPoint_le {N l : ℕ} (h : 2 * freq N l ≤ scale l) :
    ‖peakPoint N l‖ ≤ 1 - 1 / (4 * freq N l * scale l) := by
  have hs := scale_pos l
  have hf := freq_ge N l
  have hf0 : 0 < freq N l := by linarith
  have hr := peak_re_ge N l
  have hn := norm_peak N l
  have h0 := peak_ne N l
  have e : ‖peakPoint N l‖ ^ 2 = 1 - (2 * (peak N l).re - 1) / scale l ^ 2 := by
    rw [peakPoint, show (1 : ℂ) - 1 / peak N l = (peak N l - 1) / peak N l by field_simp,
      norm_div, div_pow, hn, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity),
      ← hn, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have h1 : scale l / (2 * freq N l) ≤ 2 * (peak N l).re - 1 := by
    have a1 : 1 ≤ scale l / (2 * freq N l) := by rw [one_le_div (by positivity)]; exact h
    linarith
  have h2 : 1 / (2 * freq N l * scale l) ≤ (2 * (peak N l).re - 1) / scale l ^ 2 := by
    calc _ = scale l / (2 * freq N l) / scale l ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  set t := 1 / (4 * freq N l * scale l) with ht
  have h3 : 1 / (2 * freq N l * scale l) = 2 * t := by rw [ht]; field_simp; norm_num
  have h4 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; nlinarith [scale_ge l]
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [e]
  nlinarith [sq_nonneg t]

end
end DurenTauberianCoefficients
