module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraDensity.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraMargins
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Section 4.2. The actual density parameter is the square of the truncated
support size divided by Q. Keep the full scale factor r I f^33 throughout.
-/

@[expose] public section

namespace Erdos66.Digit.Cut

open Finset

variable {θ r b y d₀ d Q μ : ℝ}

theorem support_product {m : Fin 16 → ℕ} {p : ℕ}
    (hm : ∀ i, 2 ≤ m i) (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p) :
    (p : ℝ) ^ 16 ≤ ((∏ i, (p + m i - 2) : ℕ) : ℝ) ∧
      ((∏ i, (p + m i - 2) : ℕ) : ℝ) ≤ (1 + θ) ^ 16 * (p : ℝ) ^ 16 := by
  have hc (i : Fin 16) : ((p + m i - 2 : ℕ) : ℝ) ≤ (1 + θ) * p := by
    rw [Nat.cast_sub (by have := hm i; omega), Nat.cast_add, Nat.cast_ofNat]
    linarith [hp i]
  rw [Nat.cast_prod]
  constructor
  · calc
      _ = ∏ _ : Fin 16, (p : ℝ) := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦
        Nat.cast_le.mpr (by have := hm i; omega))
  · calc
      _ ≤ ∏ _ : Fin 16, ((1 + θ) * p) := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun i _ ↦ hc i)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow]

structure Normalized (θ r b μ : ℝ) : Prop where
  margin : Margin θ
  r0 : 0 ≤ r
  size : 1 ≤ θ * r
  b1 : 1 ≤ b
  lower : (1 - θ) ^ 2 * (r * b) ≤ μ
  upper : μ ≤ (1 + θ) ^ 34 * (r * b)

private theorem low_square (a r b y : ℝ) :
    (a * r * (b * y)) ^ 2 = a ^ 2 * (r * b) * (r * b * y ^ 2) := by ring

private theorem high_square (a r b y : ℝ) :
    (a * r * (a ^ 16 * (b * y))) ^ 2 = a ^ 34 * (r * b) * (r * b * y ^ 2) := by ring

theorem normalized (hθ : Margin θ) (hr : 0 ≤ r) (hs : 1 ≤ θ * r)
    (hb : 1 ≤ b) (hy : 0 ≤ y) (hQ : 0 < Q) (hscale : Q = r * b * y ^ 2)
    (h₀ : b * y ≤ d₀) (h₁ : d₀ ≤ (1 + θ) ^ 16 * (b * y))
    (hlo : (r - 1) * d₀ ≤ d) (hhi : d ≤ (r + 1) * d₀) :
    Normalized θ r b (d ^ 2 / Q) := by
  have hp := hθ.pos
  have hb0 := zero_le_one.trans hb
  have hd₀ := (mul_nonneg hb0 hy).trans h₀
  have hr' : (1 - θ) * r ≤ r - 1 := by nlinarith only [hs]
  have hr0 := mul_nonneg (sub_nonneg.mpr hθ.le_one) hr
  have hl := (mul_le_mul hr' h₀ (mul_nonneg hb0 hy) (hr0.trans hr')).trans hlo
  have h := mul_nonneg hr0 (mul_nonneg hb0 hy)
  refine ⟨hθ, hr, hs, hb, ?_, ?_⟩
  · rw [le_div_iff₀ hQ, hscale, ← low_square]
    exact pow_le_pow_left₀ h hl _
  · rw [div_le_iff₀ hQ, hscale, ← high_square]
    exact pow_le_pow_left₀ (h.trans hl) (hhi.trans
      (mul_le_mul (by nlinarith only [hs]) h₁ hd₀ (by positivity))) _

namespace Normalized

variable (h : Normalized θ r b μ)

include h

theorem base_nonneg : 0 ≤ r * b := mul_nonneg h.r0 (zero_le_one.trans h.b1)

theorem lo : 1 ≤ μ := by
  have hr4 : 4 ≤ r := by nlinarith only [h.margin.small, h.r0, h.size]
  have hs : 1 / 4 ≤ (1 - θ) ^ 2 := by nlinarith only [h.margin.small]
  calc
    _ = (1 / 4 : ℝ) * (4 * 1) := by norm_num
    _ ≤ (1 - θ) ^ 2 * (r * b) := mul_le_mul hs
      (mul_le_mul hr4 h.b1 zero_le_one h.r0) (by norm_num) (sq_nonneg _)
    _ ≤ μ := h.lower

theorem hi {K : ℝ} (hrK : r ≤ K) : μ ≤ 4 * K * b := by
  rw [mul_assoc]
  exact h.upper.trans (mul_le_mul h.margin.power34
    (mul_le_mul_of_nonneg_right hrK (zero_le_one.trans h.b1)) h.base_nonneg (by norm_num))

theorem scale_low :
    (1 - 85 * θ) * μ ≤ (1 - 2 * θ) * (1 - θ) ^ 49 * (r * b) := by
  have h0 : 0 ≤ 1 - 85 * θ := by linarith [h.margin.small]
  refine (mul_le_mul_of_nonneg_left h.upper h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.margin.low_ratio h.base_nonneg

theorem scale_high :
    (1 + 2 * θ) * (1 + θ) ^ 49 * (r * b) ≤ (1 + 110 * θ) * μ := by
  have h0 : 0 ≤ 1 + 110 * θ := by linarith [h.margin.pos]
  refine (mul_le_mul_of_nonneg_right h.margin.high_ratio h.base_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.lower h0

end Normalized

end Erdos66.Digit.Cut
