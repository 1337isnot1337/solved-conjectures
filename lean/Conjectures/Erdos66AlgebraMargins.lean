module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraMargins.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraTruncate
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith

/-!
Section 4.2. Explicit margins. Bernoulli's inequality and
(1−θ)(1+θ) ≤ 1 suffice for both ratios, including the coefficient 110.
-/

@[expose] public section

namespace Erdos66.Digit.Cut

structure Margin (θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1 / 2000

private theorem shuffle (a b c r i f : ℝ) :
    a * (b * c) * (r * (i * f)) = a * r * (b * i * (c * f)) := by ring

namespace Margin

variable {θ : ℝ} (h : Margin θ)

include h

theorem le_one : θ ≤ 1 := by linarith [h.small]

theorem lower_power (n : ℕ) : 1 - (n : ℝ) * θ ≤ (1 - θ) ^ n := by
  have hh := one_add_mul_le_pow (by linarith [h.small] : -2 ≤ -θ) n
  simpa only [mul_neg, sub_eq_add_neg] using hh

theorem reciprocal_power (n : ℕ) : (1 - (n : ℝ) * θ) * (1 + θ) ^ n ≤ 1 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  calc
    _ ≤ (1 - θ) ^ n * (1 + θ) ^ n :=
      mul_le_mul_of_nonneg_right (h.lower_power n) (pow_nonneg h0 _)
    _ = ((1 - θ) * (1 + θ)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg h1 h0) (by nlinarith [sq_nonneg θ])

theorem power34 : (1 + θ) ^ 34 ≤ 4 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hh := h.reciprocal_power 34
  norm_num only [Nat.cast_ofNat] at hh
  calc
    _ ≤ (4 * (1 - 34 * θ)) * (1 + θ) ^ 34 :=
      le_mul_of_one_le_left (pow_nonneg h0 _) (by linarith [h.small])
    _ ≤ 4 := by rw [mul_assoc]; exact mul_le_of_le_one_right (by norm_num) hh

theorem low_ratio :
    (1 - 85 * θ) * (1 + θ) ^ 34 ≤ (1 - 2 * θ) * (1 - θ) ^ 49 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hh := h.reciprocal_power 34
  have hl := h.lower_power 49
  norm_num only [Nat.cast_ofNat] at hh hl
  calc
    _ ≤ ((1 - 51 * θ) * (1 - 34 * θ)) * (1 + θ) ^ 34 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (pow_nonneg h0 _)
    _ ≤ 1 - 51 * θ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by linarith [h.small]) hh
    _ ≤ (1 - 2 * θ) * (1 - 49 * θ) := by nlinarith [sq_nonneg θ]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith [h.small])

theorem high_ratio :
    (1 + 2 * θ) * (1 + θ) ^ 49 ≤ (1 + 110 * θ) * (1 - θ) ^ 2 := by
  have h0 : 0 ≤ 1 + θ := by linarith [h.pos]
  have hc : 0 ≤ 1 + 110 * θ := by linarith [h.pos]
  have hh := h.reciprocal_power 49
  norm_num only [Nat.cast_ofNat] at hh
  have haux : 1 + 2 * θ ≤ (1 + 110 * θ) * (1 - 51 * θ) := by
    nlinarith [h.pos, mul_nonneg h.pos.le (sub_nonneg.mpr h.small)]
  have hstep : 1 - 51 * θ ≤ (1 - θ) ^ 2 * (1 - 49 * θ) := by
    calc
      _ ≤ (1 - 2 * θ) * (1 - 49 * θ) := by nlinarith [sq_nonneg θ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (by linarith [h.small])
  calc
    _ ≤ ((1 + 110 * θ) * ((1 - θ) ^ 2 * (1 - 49 * θ))) * (1 + θ) ^ 49 :=
      mul_le_mul_of_nonneg_right (haux.trans (mul_le_mul_of_nonneg_left hstep hc)) (pow_nonneg h0 _)
    _ ≤ _ := by
      rw [← mul_assoc (1 + 110 * θ), mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg _)) hh

theorem high_ratio_two : (1 + 2 * θ) * (1 + θ) ^ 49 ≤ 2 * (1 - θ) ^ 2 :=
  h.high_ratio.trans (mul_le_mul_of_nonneg_right (by linarith [h.small]) (sq_nonneg _))

theorem scaled_low {r I f : ℝ} (hr : 1 ≤ θ * r) (hr0 : 0 ≤ r) (hI : 0 ≤ I)
    (hf : 1 ≤ θ * f) (hf0 : 0 ≤ f) :
    (1 - 2 * θ) * (1 - θ) ^ 49 * (r * (I * f ^ 33)) ≤
      (r - 2) * ((1 - θ) ^ 16 * I * (f - 1) ^ 33) := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  have h2 : 0 ≤ 1 - 2 * θ := by linarith [h.small]
  have hfr : (1 - θ) * f ≤ f - 1 := by nlinarith
  have hrr : (1 - 2 * θ) * r ≤ r - 2 := by nlinarith
  calc
    _ = ((1 - 2 * θ) * r) * ((1 - θ) ^ 16 * I * ((1 - θ) * f) ^ 33) := by
      rw [show 49 = 16 + 33 by decide, pow_add, mul_pow]
      exact shuffle _ _ _ _ _ _
    _ ≤ _ := mul_le_mul hrr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h1 hf0) hfr _)
        (mul_nonneg (pow_nonneg h1 _) hI))
      (by positivity) ((mul_nonneg h2 hr0).trans hrr)

theorem scaled_high {r I f : ℝ} (hr : 1 ≤ θ * r) (hr0 : 0 ≤ r) (hI : 0 ≤ I)
    (hf : 1 ≤ θ * f) (hf0 : 0 ≤ f) :
    (r + 2) * ((1 + θ) ^ 16 * I * (f + 1) ^ 33) ≤
      (1 + 2 * θ) * (1 + θ) ^ 49 * (r * (I * f ^ 33)) := by
  have h1 := h.pos
  have hfr : f + 1 ≤ (1 + θ) * f := by nlinarith
  have hrr : r + 2 ≤ (1 + 2 * θ) * r := by nlinarith
  calc
    _ ≤ ((1 + 2 * θ) * r) * ((1 + θ) ^ 16 * I * ((1 + θ) * f) ^ 33) :=
      mul_le_mul hrr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfr _)
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [show 49 = 16 + 33 by decide, pow_add, mul_pow]
      exact (shuffle _ _ _ _ _ _).symm

end Margin

end Erdos66.Digit.Cut
