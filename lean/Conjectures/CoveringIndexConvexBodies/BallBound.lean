import Conjectures.CoveringIndexConvexBodies.Disc
import Conjectures.CoveringIndexConvexBodies.SphereCover
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# The covering index of the ball

Proposition 11 of the written proof: `coin (B ^ d) ≤ U(d) < 4 * 7 ^ ((d - 1) / 2)` for `d ≥ 26`.
-/

open Set Metric Module
open scoped Real

namespace CoveringIndexConvexBodies

/-- The explicit bound `U(d)` of Proposition 11. -/
noncomputable def ballBound (d : ℕ) : ℝ :=
  4 + 1.576 * 2 ^ d * √(2 * π * (d + 1)) * (1 + (d - 1) * Real.log (2 * d - 1))

/-- `N_{1/2}(B ^ d) ≤ 1 + |S|` if the caps of radius `π / 6` with centres in `S` cover the
sphere (Lemma 8). -/
lemma covNum_ball_le {d : ℕ} (S : Finset (sphere (0 : Euc d) 1))
    (hS : ∀ x : sphere (0 : Euc d) 1, ∃ u ∈ S,
      InnerProductGeometry.angle (x : Euc d) u ≤ π / 6) :
    covNum (1 / 2) (closedBall (0 : Euc d) 1) ≤ 1 + S.card := by
  classical
  have hpi := Real.pi_pos
  refine (covNum_closedBall_le (S.image (↑)) ?_ ?_).trans
    (Nat.add_le_add_left Finset.card_image_le 1)
  · intro u hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    exact mem_sphere_zero_iff_norm.1 v.2
  · intro x hx
    obtain ⟨u, hu, h⟩ := hS ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    refine ⟨u, Finset.mem_image_of_mem _ hu, ?_⟩
    rw [← Real.cos_pi_div_six]
    exact (angle_le_iff hx (mem_sphere_zero_iff_norm.1 u.2) (by positivity) (by linarith)).1 h

lemma exp_numeric : Real.exp 0.4548 ≤ 1.576 := by
  refine (Real.exp_bound' (n := 6) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma sqrt_three_lt : √3 < 1.732051 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The estimate `sin φ ^ (-(d - 1)) ≤ 1.576 * 2 ^ (d - 1)` for `φ = π / 6 - π / (12 d)`. -/
lemma one_div_sin_pow_le {d : ℕ} (hd : 26 ≤ d) :
    0 < Real.sin (π / 6 - π / (12 * d)) ∧
      1 / Real.sin (π / 6 - π / (12 * d)) ^ (d - 1) ≤ 1.576 * 2 ^ (d - 1) := by
  have hd' : (26 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpi := Real.pi_pos
  have hpi' := Real.pi_lt_d6
  set η := π / (12 * d)
  have hη : 0 < η := by positivity
  have hηd : η * d = π / 12 := by simp only [η]; field_simp
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' := sqrt_three_lt
  have h30 := Real.sqrt_nonneg 3
  let y := √3 * η + η ^ 2 / 2
  have hy0 : 0 < y := by positivity
  have hyd : y * d ≤ 0.4548 := by
    have e1 : y * d = √3 * (η * d) + (η * d) * η / 2 := by simp only [y]; ring
    have e2 : η * 26 ≤ π / 12 := by nlinarith
    rw [e1, hηd]
    have e3 : √3 * (π / 12) ≤ 1.732051 * (3.141593 / 12) :=
      mul_le_mul h3'.le (by linarith) (by positivity) (by norm_num)
    have e4 : π / 12 * η ≤ 3.141593 / 12 * (3.141593 / 12 / 26) :=
      mul_le_mul (by linarith) (by linarith) hη.le (by norm_num)
    norm_num at e3 e4 ⊢
    linarith
  have hy1 : y < 1 := by nlinarith
  have hsin : (1 - y) / 2 ≤ Real.sin (π / 6 - η) := by
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have e1 := Real.one_sub_sq_div_two_le_cos (x := η)
    have e2 := Real.sin_le hη.le
    have e3 := mul_le_mul_of_nonneg_left e2 h30
    simp only [y]
    linarith
  have hpos : 0 < (1 - y) / 2 := by linarith
  refine ⟨hpos.trans_le hsin, ?_⟩
  have h1y : 0 < 1 - y := by linarith
  have hexp : 1 / (1 - y) ≤ Real.exp (y / (1 - y)) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have hcast : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hle : (1 / (1 - y)) ^ (d - 1) ≤ 1.576 := by
    refine (pow_le_pow_left₀ (by positivity) hexp _).trans ?_
    rw [← Real.exp_nat_mul, hcast]
    refine (Real.exp_le_exp.2 ?_).trans exp_numeric
    rw [mul_div_assoc', div_le_iff₀ h1y]
    nlinarith
  calc 1 / Real.sin (π / 6 - η) ^ (d - 1) ≤ 1 / ((1 - y) / 2) ^ (d - 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le hsin _)
    _ = (1 / (1 - y)) ^ (d - 1) * 2 ^ (d - 1) := by
        rw [← mul_pow, ← one_div_pow]
        congr 1
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)

/-- Proposition 11, first inequality. -/
theorem coin_ball_le {d : ℕ} (hd : 26 ≤ d) :
    coin (closedBall (0 : Euc d) 1) ≤ ballBound d := by
  have hd' : (26 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpi := Real.pi_pos
  obtain ⟨hs, hs'⟩ := one_div_sin_pow_le hd
  have hηd : π / (12 * d) * d = π / 12 := by field_simp
  have hη : 0 < π / (12 * d) := by positivity
  have hcast : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hφη : (π / 6 - π / (12 * d)) / (π / (12 * d)) = 2 * d - 1 := by field_simp; ring
  generalize hgη : π / (12 * d) = η at *
  have hη6 : η * 26 ≤ π / 12 := by nlinarith
  obtain ⟨S, hS, hSc⟩ := exists_sphere_cover (d := d) (by omega) hη (by linarith) rfl
  have h2 : coin (closedBall (0 : Euc d) 1) ≤ 2 * (1 + S.card) := by
    have := coin_le_two_mul (covNum_ball_le S hS)
    push_cast at this
    exact this
  have hlow := le_capSize (d := d) (by omega) (φ := π / 6 - η) (by linarith) (by linarith)
  have hrat := capSize_div_le (d := d) (by omega) hη (show η ≤ π / 6 - η by linarith)
    (by linarith)
  rw [hφη] at hrat
  have hsq : 0 < √(2 * π * (d + 1)) := by positivity
  have hlow' : 0 < Real.sin (π / 6 - η) ^ (d - 1) / √(2 * π * (d + 1)) := by positivity
  have hcpos : 0 < capSize d (π / 6 - η) := hlow'.trans_le hlow
  have hcη : 0 < capSize d η := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    exact div_pos (integral_sin_pos _ hη (by linarith)) (integral_sin_pos _ hpi le_rfl)
  have hlog : Real.log (capSize d (π / 6 - η) / capSize d η) ≤
      (d - 1) * Real.log (2 * d - 1) := by
    refine (Real.log_le_log (by positivity) hrat).trans ?_
    rw [Real.log_pow, hcast]
  have hlogpos : 0 ≤ Real.log (2 * d - 1) := Real.log_nonneg (by linarith)
  have hinv : 1 / capSize d (π / 6 - η) ≤ √(2 * π * (d + 1)) * (1.576 * 2 ^ (d - 1)) := by
    refine (one_div_le_one_div_of_le hlow' hlow).trans ?_
    rw [one_div_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hs' hsq.le
  have hfin : 1 / capSize d (π / 6 - η) *
      (1 + Real.log (capSize d (π / 6 - η) / capSize d η)) ≤
      √(2 * π * (d + 1)) * (1.576 * 2 ^ (d - 1)) * (1 + (d - 1) * Real.log (2 * d - 1)) := by
    refine (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hinv ?_)
    have : 0 ≤ ((d : ℝ) - 1) * Real.log (2 * d - 1) := mul_nonneg (by linarith) hlogpos
    linarith
  have hpow : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [ballBound, hpow]
  linarith

/-! ### The numerical comparison -/

lemma ballBound_step {d : ℕ} (hd : 26 ≤ d) : ballBound (d + 1) ≤ 2.64 * ballBound d := by
  have hd' : (26 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have h1 : √(2 * π * ((d + 1 : ℕ) + 1)) ≤ 1.019 * √(2 * π * (d + 1)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    nlinarith
  have hl1 : 1 ≤ Real.log (2 * d - 1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hl2 : Real.log (2 * (d + 1 : ℕ) - 1) ≤ Real.log (2 * d - 1) + 2 / (2 * d - 1) := by
    have hq : (0 : ℝ) < 2 * d - 1 := by linarith
    have e1 : (2 * ((d + 1 : ℕ) : ℝ) - 1) = (2 * d - 1) * (1 + 2 / (2 * d - 1)) := by
      push_cast
      field_simp
      ring
    have hq' : 0 < 2 / (2 * (d : ℝ) - 1) := by positivity
    rw [e1, Real.log_mul hq.ne' (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (2 * (d : ℝ) - 1) by positivity)]
  have h2 : 1 + (((d + 1 : ℕ) : ℝ) - 1) * Real.log (2 * (d + 1 : ℕ) - 1) ≤
      1.1 * (1 + (d - 1) * Real.log (2 * d - 1)) := by
    have e2 : (d : ℝ) * (2 / (2 * d - 1)) ≤ 1.02 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
    have e3 := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ d by linarith)
    push_cast at e3 ⊢
    rw [add_sub_cancel_right]
    nlinarith
  have hL : 0 < 1 + ((d : ℝ) - 1) * Real.log (2 * d - 1) := by
    have : 0 ≤ ((d : ℝ) - 1) * Real.log (2 * d - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h3 := mul_le_mul h1 h2 (by
    have : 0 ≤ Real.log (2 * ((d + 1 : ℕ) : ℝ) - 1) := Real.log_nonneg (by push_cast; linarith)
    have : 0 ≤ (((d + 1 : ℕ) : ℝ) - 1) * Real.log (2 * (d + 1 : ℕ) - 1) :=
      mul_nonneg (by push_cast; linarith) this
    linarith) (by positivity)
  have h4 : 0 ≤ (2 : ℝ) ^ d * (√(2 * π * (d + 1)) * (1 + (d - 1) * Real.log (2 * d - 1))) := by
    positivity
  have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1.576 * 2 ^ (d + 1) by positivity)
  rw [ballBound, ballBound]
  rw [pow_succ] at h5 ⊢
  linarith

lemma ballBound_base : ballBound 26 < 4 * √7 ^ 25 := by
  have hpi := Real.pi_lt_d6
  have h1 : √(2 * π * ((26 : ℕ) + 1)) ≤ 13.03 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    norm_num
    linarith
  have h2 : Real.log (2 * (26 : ℕ) - 1) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have e2 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [e1]
    refine le_trans ?_ e2
    norm_num
  have h3 : (2.645 : ℝ) ≤ √7 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : √7 ^ 25 = 7 ^ 12 * √7 := by
    rw [show (25 : ℕ) = 2 * 12 + 1 by norm_num, pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
  have h5 : √(2 * π * ((26 : ℕ) + 1)) * (1 + ((26 : ℕ) - 1) * Real.log (2 * (26 : ℕ) - 1)) ≤
      13.03 * 101 := by
    refine mul_le_mul h1 (by norm_num at h2 ⊢; linarith) ?_ (by norm_num)
    have : 0 ≤ Real.log (2 * (26 : ℕ) - 1) := Real.log_nonneg (by norm_num)
    norm_num at this ⊢
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1.576 * 2 ^ 26 by positivity)
  rw [ballBound, h4]
  norm_num at h6 h3 ⊢
  linarith

lemma ballBound_lt_sqrt {d : ℕ} (hd : 26 ≤ d) : ballBound d < 4 * √7 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => exact ballBound_base
  | succ d hd ih =>
    have h3 : (2.64 : ℝ) ≤ √7 := Real.le_sqrt_of_sq_le (by norm_num)
    have h4 : √7 ^ (d + 1 - 1) = √7 * √7 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h5 : 0 < √7 ^ (d - 1) := by positivity
    rw [h4]
    have := ballBound_step hd
    nlinarith

lemma sqrt_seven_pow {d : ℕ} (hd : 1 ≤ d) : √7 ^ (d - 1) = (7 : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_sub hd,
    Nat.cast_one]
  congr 1
  ring

/-- Proposition 11, second inequality. -/
theorem ballBound_lt {d : ℕ} (hd : 26 ≤ d) : ballBound d < 4 * (7 : ℝ) ^ (((d : ℝ) - 1) / 2) :=
  sqrt_seven_pow (d := d) (by omega) ▸ ballBound_lt_sqrt hd

/-- A crude upper bound, which gives `U(d) ≤ 2 ^ (d + o(d))`. -/
lemma ballBound_le_crude {d : ℕ} (hd : 26 ≤ d) : ballBound d ≤ 50 * (d ^ 3 * 2 ^ d) := by
  have hd' : (26 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have h1 : √(2 * π * (d + 1)) ≤ 7 * (d + 1) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.pi_lt_d2]
  have h2 : Real.log (2 * d - 1) ≤ 2 * d - 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d - 1 by linarith)]
  have h0 : 0 ≤ Real.log (2 * d - 1) := Real.log_nonneg (by linarith)
  have h3 : 1 + ((d : ℝ) - 1) * Real.log (2 * d - 1) ≤ 2 * d ^ 2 := by nlinarith
  have h4 := mul_le_mul h1 h3 (by nlinarith) (by positivity)
  have h5 : 7 * ((d : ℝ) + 1) * (2 * d ^ 2) ≤ 15 * d ^ 3 := by
    nlinarith [sq_nonneg (d : ℝ), pow_pos (show (0 : ℝ) < d by linarith) 2]
  have h6 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h7 : (1 : ℝ) ≤ d ^ 3 := one_le_pow₀ (by linarith)
  have h8 := mul_le_mul_of_nonneg_left (h4.trans h5) (show (0 : ℝ) ≤ 1.576 * 2 ^ d by positivity)
  have h9 : (1 : ℝ) ≤ d ^ 3 * 2 ^ d := one_le_mul_of_one_le_of_one_le h7 h6
  rw [ballBound]
  linarith

end CoveringIndexConvexBodies
