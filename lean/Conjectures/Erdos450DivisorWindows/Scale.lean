import Conjectures.Erdos450DivisorWindows.DivisorLogSum
import Conjectures.Erdos450DivisorWindows.PrimeSums

/-!
# Scalar estimates for `F(H) = (log H)^{-δ} (log log H)^{-3/2}`

Throughout `ℓ = log H`.  These lemmas compare the various error terms of the upper bound with
`F(H)` (`inv_le_four_F`, `F_compare`) and rewrite `Φ(z) = (log z)^{2-δ} (log log z)^{-3/2}`.
-/

namespace Erdos450DivisorWindows

/-- `F` written in terms of `ℓ = log H`. -/
noncomputable def Fl (ℓ : ℝ) : ℝ := 1 / (ℓ ^ fordDelta * Real.log ℓ ^ ((3 : ℝ) / 2))

theorem densityOrder_eq {H : ℝ} : densityOrder H = Fl (Real.log H) := rfl

theorem Fl_pos {ℓ : ℝ} (hℓ : 1 < ℓ) : 0 < Fl ℓ := by
  have h0 : 0 < ℓ := by linarith
  have h1 : 0 < Real.log ℓ := Real.log_pos hℓ
  unfold Fl; positivity

theorem half_pow_ge : ((1 : ℝ) / 4) ≤ ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) := by
  have := Real.rpow_le_rpow_of_exponent_ge (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (show (3 : ℝ) / 2 ≤ 2 by norm_num)
  rw [show ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 by norm_num] at this
  exact this

/-- `1/ℓ ≤ 4 F`. -/
theorem inv_le_four_F {ℓ : ℝ} (hℓ : 1 < ℓ) : 1 / ℓ ≤ 4 * Fl ℓ := by
  have h0 : 0 < ℓ := by linarith
  have hl : 0 < Real.log ℓ := Real.log_pos hℓ
  have h1 : Real.log ℓ ≤ 2 * ℓ ^ ((1 : ℝ) / 2) := by
    have := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    linarith
  have h2 : Real.log ℓ ^ ((3 : ℝ) / 2) ≤ 4 * ℓ ^ ((3 : ℝ) / 4) := by
    calc Real.log ℓ ^ ((3 : ℝ) / 2) ≤ (2 * ℓ ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hl.le h1 (by norm_num)
      _ = 2 ^ ((3 : ℝ) / 2) * ℓ ^ ((3 : ℝ) / 4) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h0.le _), ← Real.rpow_mul h0.le]
          norm_num
      _ ≤ 4 * ℓ ^ ((3 : ℝ) / 4) := by
          gcongr
          calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
  have h3 : ℓ ^ fordDelta * ℓ ^ ((3 : ℝ) / 4) ≤ ℓ := by
    rw [← Real.rpow_add h0]
    calc ℓ ^ (fordDelta + 3 / 4) ≤ ℓ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hℓ.le (by linarith [fordDelta_lt_quarter])
      _ = ℓ := Real.rpow_one ℓ
  have hD : 0 < ℓ ^ fordDelta * Real.log ℓ ^ ((3 : ℝ) / 2) := by positivity
  unfold Fl
  rw [mul_one_div, div_le_div_iff₀ h0 hD]
  have hδ : 0 ≤ ℓ ^ fordDelta := by positivity
  calc 1 * (ℓ ^ fordDelta * Real.log ℓ ^ ((3 : ℝ) / 2))
      ≤ ℓ ^ fordDelta * (4 * ℓ ^ ((3 : ℝ) / 4)) := by rw [one_mul]; gcongr
    _ = 4 * (ℓ ^ fordDelta * ℓ ^ ((3 : ℝ) / 4)) := by ring
    _ ≤ 4 * ℓ := by gcongr

/-- If `x ≥ ℓ/2000` and `log x ≥ (log ℓ)/2` then `F` at `x` is at most `8000 F(ℓ)`. -/
theorem F_compare {x ℓ : ℝ} (hℓ : 1 < ℓ) (hx : ℓ / 2000 ≤ x) (hlog : Real.log ℓ / 2 ≤ Real.log x) :
    Fl x ≤ 8000 * Fl ℓ := by
  have h0 : 0 < ℓ := by linarith
  have hl : 0 < Real.log ℓ := Real.log_pos hℓ
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hlx : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlog
  have hA : ℓ ^ fordDelta / 2000 ≤ x ^ fordDelta := by
    have h2000 : (2000 : ℝ) ^ fordDelta ≤ 2000 := by
      calc (2000 : ℝ) ^ fordDelta ≤ 2000 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) fordDelta_lt_one.le
        _ = 2000 := Real.rpow_one _
    calc ℓ ^ fordDelta / 2000 ≤ ℓ ^ fordDelta / 2000 ^ fordDelta := by
          gcongr
      _ = (ℓ / 2000) ^ fordDelta := (Real.div_rpow h0.le (by norm_num) _).symm
      _ ≤ x ^ fordDelta := Real.rpow_le_rpow (by positivity) hx fordDelta_pos.le
  have hB : Real.log ℓ ^ ((3 : ℝ) / 2) / 4 ≤ Real.log x ^ ((3 : ℝ) / 2) := by
    calc Real.log ℓ ^ ((3 : ℝ) / 2) / 4 = (1 / 4) * Real.log ℓ ^ ((3 : ℝ) / 2) := by ring
      _ ≤ ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) * Real.log ℓ ^ ((3 : ℝ) / 2) := by
          gcongr; exact half_pow_ge
      _ = (Real.log ℓ / 2) ^ ((3 : ℝ) / 2) := by
          rw [← Real.mul_rpow (by norm_num) hl.le]; ring_nf
      _ ≤ Real.log x ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hlog (by norm_num)
  have hDl : 0 < ℓ ^ fordDelta * Real.log ℓ ^ ((3 : ℝ) / 2) := by positivity
  have hDx : 0 < x ^ fordDelta * Real.log x ^ ((3 : ℝ) / 2) := by positivity
  unfold Fl
  rw [mul_one_div, div_le_div_iff₀ hDx hDl, one_mul]
  have := mul_le_mul hA hB (by positivity) (by positivity)
  nlinarith

/-- `ℓ^θ / (ℓ (log ℓ)^{3/2}) = F(ℓ)`. -/
theorem theta_div_eq {ℓ : ℝ} (h0 : 0 < ℓ) :
    ℓ ^ theta / Real.log ℓ ^ ((3 : ℝ) / 2) / ℓ = Fl ℓ := by
  unfold Fl theta
  rw [Real.rpow_sub h0, Real.rpow_one]
  field_simp

/-- `Φ(z)/(log z)² = F` at `log z`. -/
theorem fordPhi_div_sq {z : ℝ} (hz : 0 < Real.log z) :
    fordPhi z / Real.log z ^ 2 = Fl (Real.log z) := by
  unfold fordPhi Fl
  rw [Real.rpow_sub hz, Real.rpow_two]
  field_simp

/-- `Φ(p)/(p log p) = (log p)^θ / (p (log log p)^{3/2})`. -/
theorem fordPhi_div_mul_log {p : ℝ} (hp : 0 < p) (hl : 0 < Real.log p) :
    fordPhi p / (p * Real.log p) =
      Real.log p ^ theta / (p * Real.log (Real.log p) ^ ((3 : ℝ) / 2)) := by
  unfold fordPhi theta
  rw [show (2 : ℝ) - fordDelta = (1 - fordDelta) + 1 by ring, Real.rpow_add hl, Real.rpow_one]
  field_simp

theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2 := Nat.lt_floor_add_one x
  have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  linarith

end Erdos450DivisorWindows
